// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Edits a program at random, and checks each patched file by following its references.

use crate::programs::{define, object_of, returns};
use crate::reader::{load_alignment, number, range};
use base::{ItemId, Name};
use link::{Relinker, Update};
use object::{
    Batch, Code, Contents, Data, Declaration, Definition, Field, Object, Pointer, Relocation,
    Runtime, Symbol,
};
use pool::Pool;
use std::lang::rust::native::HashMap;

const ITEMS: u64 = 15;

const MAIN: u64 = 100;

const NOP: u8 = 0x90;

const JUMP: u8 = 0xe9;

const LEA_RAX: [u8; 3] = [0x48, 0x8d, 0x05];

/// A file, and whether its last update was a patch.
#[derive(Drop)]
struct Output {
    relinker: Relinker,
    file: Vec<u8>,
    was_patched: bool,
}

impl Output {
    fn new() -> Self {
        Output {
            relinker: Relinker::new(),
            file: Vec::new(),
            was_patched: false,
        }
    }

    /// Says whether the objects link, on which the two linkers must agree.
    fn update(&mut self, objects: Vec<Object>) -> bool {
        let pool = Pool::new(1);
        let links = link::link(&objects, &pool).is_ok();

        let Ok(update) = self.relinker.link(objects, &pool) else {
            assert!(!links);
            return false;
        };
        assert!(links);

        match update {
            Update::Whole(rope) => {
                self.file = rope.to_vec();
                self.was_patched = false;
            }
            Update::Patches(patches) => {
                for patch in &patches {
                    overwrite(
                        self.file.as_mut_slice(),
                        patch.offset() as usize,
                        patch.bytes(),
                    );
                }
                self.was_patched = true;
            }
        }
        true
    }
}

fn overwrite(file: &mut [u8], start: usize, bytes: &[u8]) {
    for index in 0..bytes.len() {
        *file
            .get_mut(start.saturating_add(index))
            .expect("the patch is inside") = bytes[index];
    }
}

fn below(state: &mut u64, bound: u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
    (*state >> 33)
        .checked_rem(bound)
        .expect("the bound isn't zero")
}

fn symbol(item: u64) -> Symbol {
    let id = ItemId::from_bits(item);
    match item % 5 {
        0 => Symbol::Function(id),
        1 => Symbol::Thunk(id),
        2 => Symbol::Recipe(id),
        3 => Symbol::Shortcut(id),
        _ => Symbol::Static(id),
    }
}

fn first_thunk() -> Symbol {
    Symbol::Thunk(ItemId::from_bits(0))
}

fn declaration(symbol: Symbol, interface: u8) -> Declaration {
    Declaration::new(symbol, Name::new("item"), vec![interface])
}

/// It loads the addresses of recipes and shortcuts, as compiled code does.
fn code(targets: &[Symbol], filler: u8, extra: usize) -> Contents {
    let (mut bytes, mut relocations) = (vec![NOP], Vec::new());
    for target in targets {
        let offset = u32::try_from(bytes.len()).expect("the code is short");
        if let Symbol::Recipe(_) | Symbol::Shortcut(_) = target {
            relocations.push(Relocation::new(offset, Field::Address(0), *target));
            bytes.extend_from_slice(&LEA_RAX);
        } else {
            relocations.push(Relocation::new(offset, Field::Near, *target));
        }
        bytes.extend_from_slice(&[0; 4]);
    }
    bytes.append(&mut vec![filler; extra]);
    Contents::Code(Code::checked(&bytes, relocations).expect("the relocations are inside"))
}

fn start(targets: &[Symbol]) -> Definition {
    Definition::new(
        declaration(Symbol::Runtime(Runtime::Start), 0),
        code(targets, NOP, 0),
    )
}

/// There are few choices, so that an edit often changes only one thing.
fn random_static(state: &mut u64) -> Contents {
    let offsets: &[u64] = match below(state, 3) {
        0 => &[],
        1 => &[0],
        _ => &[8, 16],
    };
    let (target, addend) = (symbol(2 + 2 * (below(state, 2) % 2)), below(state, 2));

    let mut pointers = Vec::new();
    for offset in offsets {
        pointers.push(Pointer::new(*offset, target, addend));
    }
    let align = if below(state, 2) == 0 { 8 } else { 256 };
    Contents::Constant(Data::new(vec![7; 24], pointers, align))
}

/// The first half of the items stay. One of the others may be removed, and is seldom referred to.
fn random_batch(item: u64, state: &mut u64) -> Batch {
    if item >= ITEMS / 2 && below(state, 3) == 0 {
        return Batch::new(Vec::new());
    }

    let contents = if let Symbol::Shortcut(_) = symbol(item) {
        Contents::Cache(8 + 8 * (below(state, 8) % 8), 8)
    } else if let Symbol::Static(_) = symbol(item) {
        random_static(state)
    } else {
        let bound = if below(state, 4) == 0 {
            ITEMS
        } else {
            ITEMS / 2
        };
        let targets = [
            first_thunk(),
            symbol(below(state, ITEMS / 2)),
            symbol(below(state, bound)),
        ];
        code(
            &targets,
            (below(state, 256) % 256) as u8,
            below(state, 200) as usize,
        )
    };

    let mut definitions = Vec::new();
    if let Symbol::Function(id) = symbol(item) {
        let label = Contents::Code(Code::new(Vec::new(), Vec::new()));
        let thunk = if below(state, 2) == 0 {
            label
        } else {
            code(&[symbol(item)], NOP, 0)
        };
        definitions.push(Definition::new(declaration(Symbol::Thunk(id), 0), thunk));
    }
    definitions.push(Definition::new(declaration(symbol(item), 0), contents));
    Batch::new(definitions)
}

fn follow(file: &[u8], place: usize) -> usize {
    place.wrapping_add(4).wrapping_add(number(file, place, 4)) % (1 << 32)
}

/// Everything that the start reaches has one address of its own, and the right bytes there.
fn check_file(file: &[u8], batches: &[Batch]) {
    let (mut addresses, mut owners) = (HashMap::new(), HashMap::new());
    let mut pending = vec![(Symbol::Runtime(Runtime::Start).key(), number(file, 24, 8))];

    while let Some((target, address)) = pending.pop() {
        let key = find(batches, target).symbol().key();
        assert_eq!(owners.insert(address, key).unwrap_or(key), key);
        match addresses.insert(key, address) {
            Some(earlier) => assert_eq!(earlier, address),
            None => check_item(file, address, find(batches, key), &mut pending),
        }
    }
}

/// For a label, this is the function that it stands for.
fn find(batches: &[Batch], key: u128) -> &Definition {
    for batch in batches {
        let mut is_found = false;
        for definition in batch.definitions() {
            is_found |= definition.symbol().key() == key;
            if is_found && definition.contents().size() > 0 {
                return definition;
            }
        }
    }
    panic!("a target isn't defined")
}

fn check_item(
    file: &[u8],
    mut address: usize,
    definition: &Definition,
    targets: &mut Vec<(u128, usize)>,
) {
    if let Contents::Constant(value) = definition.contents() {
        return check_static(file, address, value, targets);
    }
    let Contents::Code(code) = definition.contents() else {
        return;
    };
    if number(file, address, 1) == JUMP as usize
        && !matches!(definition.symbol(), Symbol::Recipe(_))
    {
        address = follow(file, address.saturating_add(1));
    }

    let mut bytes = range(file, address, code.bytes().len());
    for relocation in code.relocations() {
        let offset = (relocation.end() as usize).saturating_sub(4);
        targets.push((
            relocation.target().key(),
            follow(file, address.saturating_add(offset)),
        ));
        overwrite(bytes.as_mut_slice(), offset, &[0; 4]);
    }
    assert!(bytes.as_slice() == code.bytes());
}

fn check_static(file: &[u8], address: usize, value: &Data, targets: &mut Vec<(u128, usize)>) {
    assert_eq!(address.checked_rem(value.align() as usize), Some(0));
    assert!(range(file, address, value.bytes().len()) == value.bytes().to_vec());

    let mut filled = 0usize;
    for offset in [0, 8, 16] {
        filled += pointee(file, address.saturating_add(offset)).is_some() as usize;
    }
    assert_eq!(filled, value.pointers().len());

    for pointer in value.pointers() {
        let place = address.saturating_add(pointer.offset() as usize);
        let target = pointee(file, place).expect("the pointer is listed");
        targets.push((
            pointer.target().key(),
            target.wrapping_sub(pointer.addend() as usize),
        ));
    }
}

fn calls_main() -> Batch {
    Batch::new(vec![start(&[symbol(MAIN)])])
}

/// Adds the start, and a main that refers to every item.
fn with_main(entry: &Batch, items: &[Batch]) -> Vec<Batch> {
    let (mut batches, mut symbols) = (Vec::new(), Vec::new());
    for batch in items {
        batches.push(batch.clone());
        for definition in batch.definitions() {
            symbols.push(definition.symbol());
        }
    }
    batches.push(Batch::new(vec![Definition::new(
        declaration(symbol(MAIN), 0),
        code(&symbols, NOP, 0)
    )]));
    batches.push(entry.clone());
    batches
}

#[test]
fn random_edits() {
    let (mut state, mut output, mut patched) = (1, Output::new(), 0u32);
    let (entry, mut items) = (calls_main(), Vec::new());
    for item in 0..ITEMS {
        items.push(random_batch(item, &mut state));
    }

    for _ in 0..1000u32 {
        let item = below(&mut state, ITEMS);
        let batch = random_batch(item, &mut state);
        *items.get_mut(item as usize).expect("the item exists") = batch;

        let batches = with_main(&entry, &items);
        if output.update(vec![Object::from_batches(batches.clone(), Vec::new())]) {
            check_file(&output.file, &batches);
            patched = patched.saturating_add(output.was_patched as u32);
        }
    }
    assert!(patched > 400);
}

#[test]
fn a_label_follows_its_function() {
    let (entry, mut output) = (Batch::new(vec![start(&[first_thunk()])]), Output::new());

    for item in [0u8, 5] {
        let label = Definition::new(
            declaration(first_thunk(), 0),
            Contents::Code(Code::new(Vec::new(), Vec::new())),
        );
        let function = Definition::new(declaration(symbol(item as u64), 0), code(&[], item, 1));
        let batches = vec![entry.clone(), Batch::new(vec![label, function])];
        assert!(output.update(vec![Object::from_batches(batches.clone(), Vec::new())]));
        check_file(&output.file, &batches);
    }
    assert!(output.was_patched);
}

/// A start that calls a function of another object, which it may import.
fn two_objects(caller: &Batch, imported: &[u8], defined: u8) -> Vec<Object> {
    let mut imports = Vec::new();
    for interface in imported {
        imports.push(declaration(symbol(0), *interface));
    }
    let callee = Definition::new(declaration(symbol(0), defined), returns());
    vec![
        Object::from_batches(vec![caller.clone()], imports),
        object_of(vec![callee]),
    ]
}

#[test]
fn a_stale_or_missing_import_is_refused() {
    let (caller, mut output) = (Batch::new(vec![start(&[symbol(0)])]), Output::new());
    assert!(output.update(two_objects(&caller, &[1], 1)));
    assert!(!output.update(two_objects(&caller, &[1], 2)));
    assert!(output.update(two_objects(&caller, &[2], 2)));
    assert!(!output.update(two_objects(&caller, &[], 2)));
    assert!(output.update(two_objects(&caller, &[2], 2)));
    assert!(!output.update(two_objects(&caller, &[2, 3], 3)));
}

#[test]
fn a_start_that_moves_takes_a_whole_link() {
    let (mut output, label) = (Output::new(), Code::new(Vec::new(), Vec::new()));
    for contents in [Contents::Code(label), code(&[], 1, 1)] {
        let batches = vec![Batch::new(vec![
            Definition::new(declaration(Symbol::Runtime(Runtime::Start), 0), contents),
            Definition::new(declaration(symbol(0), 0), code(&[], 0, 1)),
        ])];
        assert!(output.update(vec![Object::from_batches(batches.clone(), Vec::new())]));
        check_file(&output.file, &batches);
    }
}

#[test]
fn a_repeated_batch_is_refused() {
    let (entry, mut output) = (Batch::new(vec![start(&[])]), Output::new());
    let batch = Batch::new(vec![Definition::new(declaration(symbol(0), 0), returns())]);
    assert!(output.update(vec![Object::from_batches(
        vec![entry.clone(), batch.clone()],
        Vec::new()
    )]));
    assert!(!output.update(vec![Object::from_batches(
        vec![entry, batch.clone(), batch],
        Vec::new()
    )]));
}

/// A recipe of this size, and a literal with this many pointers to it. Neither is listed.
fn with_pointers(size: usize, count: usize, byte: u8) -> Vec<Batch> {
    let mut pointers = Vec::new();
    for index in 0..count {
        pointers.push(Pointer::new((index as u64).saturating_mul(8), symbol(2), 0));
    }

    let value = Data::new(
        vec![byte; count.saturating_add(1).saturating_mul(8)],
        pointers,
        8,
    );
    vec![
        Batch::new(vec![Definition::new(
            declaration(symbol(2), 0),
            code(&[], byte, size)
        )]),
        Batch::new(vec![Definition::new(
            Declaration::new(a_static(), Name::new("item::string-0"), vec![0]),
            Contents::Constant(value)
        )]),
    ]
}

fn a_static() -> Symbol {
    Symbol::Static(ItemId::from_bits(1))
}

#[test]
fn a_static_and_its_pointers_are_patched() {
    let (entry, mut output, uses) = (calls_main(), Output::new(), [a_static()]);
    assert!(!is_patched(&mut output, &entry, &[], Vec::new()));

    // It is new, it gains pointers, what they point to moves, and it loses some.
    for (size, count, byte) in [(1, 1, 1), (1, 5, 2), (1000, 5, 2), (1000, 2, 3)] {
        assert!(is_patched(
            &mut output,
            &entry,
            &uses,
            with_pointers(size, count, byte)
        ));

        let (table, _) = targets_of_main(&output.file);
        let recipe = pointee(&output.file, table).expect("it starts with a pointer");
        assert_eq!(
            number(&output.file, recipe.saturating_add(size), 1),
            byte as usize
        );

        let after = table.saturating_add(count.saturating_mul(8));
        assert_eq!(pointee(&output.file, after.saturating_sub(8)), Some(recipe));

        assert_eq!(pointee(&output.file, after), None);
        assert_eq!(number(&output.file, after, 1), byte as usize);
    }
    assert!(is_patched(&mut output, &entry, &[], Vec::new()));
}

fn aligned(item: u64, align: u64) -> Batch {
    let value = Data::new(vec![7; 24], Vec::new(), align);
    Batch::new(vec![Definition::new(
        declaration(symbol(item), 0),
        Contents::Constant(value)
    )])
}

#[test]
fn a_static_moves_if_its_alignment_grows() {
    let (entry, mut output) = (calls_main(), Output::new());
    for align in [8, 4096] {
        let batches = with_main(&entry, &[aligned(4, 8), aligned(9, align)]);
        assert!(output.update(vec![Object::from_batches(batches.clone(), Vec::new())]));
        check_file(&output.file, &batches);
    }
    assert!(output.was_patched);
}

#[test]
fn a_static_that_points_to_a_removed_item_is_refused() {
    let (entry, mut output, mut items) = (calls_main(), Output::new(), with_pointers(1, 1, 0));
    items.reverse();
    assert!(output.update(vec![Object::from_batches(
        with_main(&entry, &items),
        Vec::new()
    )]));

    items.truncate(1);
    assert!(!output.update(vec![Object::from_batches(
        with_main(&entry, &items),
        Vec::new()
    )]));
}

#[test]
fn removing_a_thread_local_takes_a_whole_link() {
    let (entry, mut output) = (calls_main(), Output::new());
    let local = Batch::new(vec![define("local", Contents::ThreadLocal(8, 8))]);

    assert!(!is_patched(&mut output, &entry, &[], vec![local]));
    assert!(!is_patched(&mut output, &entry, &[], Vec::new()));
}

fn with_aligned(entry: &Batch, align: u64, size: usize) -> Vec<Object> {
    let items = [Batch::new(vec![
        define("local", Contents::ThreadLocal(8, align)),
        define("zeros", Contents::Zeroed(8, align)),
        Definition::new(declaration(symbol(0), 0), code(&[], NOP, size)),
    ])];
    vec![Object::from_batches(with_main(entry, &items), Vec::new())]
}

#[test]
fn a_patch_keeps_large_alignments() {
    let (entry, mut output) = (calls_main(), Output::new());
    for (align, size, is_patch) in [
        (1 << 13, 1, false),
        (1 << 20, 1, false),
        (1 << 20, 99, true),
    ] {
        assert!(output.update(with_aligned(&entry, align, size)));
        assert_eq!(output.was_patched, is_patch);
        assert_eq!(load_alignment(&output.file), align as usize);

        let main = follow(&output.file, number(&output.file, 24, 8).saturating_add(1));
        for offset in [1, 5] {
            let target = follow(&output.file, main.saturating_add(offset));
            assert_eq!(target.checked_rem(align as usize), Some(0));
        }
    }
}

fn with_descriptor(item: u64, has_thunk: bool) -> Batch {
    let id = ItemId::from_bits(item);
    let thunk = if has_thunk {
        code(&[Symbol::Function(id)], NOP, 0)
    } else {
        Contents::Code(Code::new(Vec::new(), Vec::new()))
    };
    let word = Data::new(vec![0; 8], vec![Pointer::new(0, Symbol::Thunk(id), 0)], 8);

    Batch::new(vec![
        Definition::new(declaration(Symbol::Thunk(id), 0), thunk),
        Definition::new(declaration(Symbol::Function(id), 0), code(&[], NOP, 0)),
        Definition::new(
            declaration(Symbol::Descriptors(id), 0),
            Contents::Constant(word)
        ),
    ])
}

fn is_patched(
    output: &mut Output,
    entry: &Batch,
    uses: &[Symbol],
    mut batches: Vec<Batch>,
) -> bool {
    let main = declaration(Symbol::Function(ItemId::from_bits(MAIN)), 0);
    batches.push(entry.clone());
    batches.push(Batch::new(vec![Definition::new(main, code(uses, NOP, 0))]));

    assert!(output.update(vec![Object::from_batches(batches, Vec::new())]));
    output.was_patched
}

/// The addresses of `main`'s first two targets.
fn targets_of_main(file: &[u8]) -> (usize, usize) {
    let mut main = follow(file, number(file, 24, 8).saturating_add(1));
    if number(file, main, 1) == JUMP as usize {
        main = follow(file, main.saturating_add(1));
    }
    (
        follow(file, main.saturating_add(1)),
        follow(file, main.saturating_add(5)),
    )
}

/// What the pointer at this address leads to. Their list follows the first page.
fn pointee(file: &[u8], place: usize) -> Option<usize> {
    for index in 0..2000usize {
        let entry = 4096 + 24 * index;
        if number(file, entry, 8) == place {
            return Some(number(file, entry + 16, 8));
        }
    }
    None
}

#[test]
fn a_descriptor_is_added_and_follows_its_thunk() {
    let (mut output, id) = (Output::new(), ItemId::from_bits(1));
    let entry = Batch::new(vec![start(&[Symbol::Function(ItemId::from_bits(MAIN))])]);
    let (uses, other) = (
        [Symbol::Descriptors(id), Symbol::Thunk(id)],
        with_descriptor(2, true),
    );
    assert!(!is_patched(&mut output, &entry, &[], vec![other.clone()]));

    for has_thunk in [false, true, false] {
        let batches = vec![other.clone(), with_descriptor(1, has_thunk)];
        assert!(is_patched(&mut output, &entry, &uses, batches));

        let (descriptor, thunk) = targets_of_main(&output.file);
        assert_eq!(pointee(&output.file, descriptor), Some(thunk));
    }
    assert!(is_patched(&mut output, &entry, &[], vec![other]));
}

fn with_slots(item: u64, size: u64) -> Batch {
    let symbol = Symbol::Shortcut(ItemId::from_bits(item));
    Batch::new(vec![Definition::new(
        declaration(symbol, 0),
        Contents::Cache(size, 8)
    )])
}

#[test]
fn slots_that_grow_move_clear_of_their_neighbors() {
    let mut output = Output::new();
    let entry = Batch::new(vec![start(&[Symbol::Function(ItemId::from_bits(MAIN))])]);
    let uses = [
        Symbol::Shortcut(ItemId::from_bits(1)),
        Symbol::Shortcut(ItemId::from_bits(2)),
    ];
    assert!(!is_patched(
        &mut output,
        &entry,
        &uses,
        vec![with_slots(1, 8), with_slots(2, 8)]
    ));

    for size in [16u64, 800, 8] {
        assert!(is_patched(
            &mut output,
            &entry,
            &uses,
            vec![with_slots(1, size), with_slots(2, 8)]
        ));

        let (grown, neighbor) = targets_of_main(&output.file);
        assert!(neighbor < grown || neighbor >= grown.saturating_add(size as usize));
    }
}
