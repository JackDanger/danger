// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The class of a variable of index 64 or more is tested even under the cofibration ⊥, beside a text that is shared under many scopes.
use antt_proved::Kernel;

const APP: u64 = 7;
const LAM: u64 = 6;
const BOT: u64 = 24;
const DIM_LAM: u64 = 28;

/// Node 2 is Type 0, node 3 is [⊥] → Type 0, and node 4 is variable 64.
fn begin() -> Vec<Vec<u64>> {
    let nodes: [&[u64]; 5] = [&[BOT], &[25, 1], &[4, 0, 0, 0], &[5, 0, 0, 2, 1], &[0, 64]];
    nodes.map(Vec::from).into()
}

/// The answer to a definition in which the variable of `binder` stands as a term, and a text with so many variables has 2^`levels` scopes.
fn answer(binder: u64, variables: u64, levels: u64) -> Vec<u8> {
    let lam = |tag, back| vec![tag, 0, back];
    let mut nodes = begin();
    nodes.extend(vec![lam(LAM, 1); 64]);
    nodes.extend([lam(binder, 1), vec![0, 100]]);
    (1..variables).for_each(|k| nodes.extend([vec![0, 100 + k], vec![APP, 2, 1]]));
    (0..levels).for_each(|_| nodes.extend([lam(LAM, 1), lam(DIM_LAM, 2), vec![APP, 2, 1]]));
    nodes.push(vec![APP, 2 * variables + 3 * levels, 1]);
    nodes.extend(vec![lam(LAM, 1); 120 + variables as usize]);
    send(nodes)
}

/// Node 3 is the type, and the last node is the body under ⊥.
fn send(mut nodes: Vec<Vec<u64>>) -> Vec<u8> {
    nodes.extend([vec![BOT], vec![30, 1, 2]]);
    ask(1, &nodes, &[0, 0, 0, 3, nodes.len() as u64 - 1])
}

/// The answer to a part of this kind.
fn ask(kind: u64, nodes: &[Vec<u64>], end: &[u64]) -> Vec<u8> {
    let head = [1 << 21, 1 << 21, kind, 0, nodes.len() as u64];
    let (mut frame, mut answer) = (Vec::new(), Vec::new());
    for mut n in [&head[..], &nodes.concat(), end].concat() {
        while n >= 128 {
            frame.push(n as u8 | 128);
            n >>= 7;
        }
        frame.push(n as u8);
    }
    assert!(Kernel::open().connect().exchange(&frame, 0, &mut answer));
    answer
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn a_dimension_never_passes_as_a_term() {
    for (variables, levels) in [(1, 1), (1, 12), (1, 40), (192, 40), (193, 8)] {
        assert_eq!(answer(LAM, variables, levels)[0], 0);
        assert!(answer(DIM_LAM, variables, levels).starts_with(b"\x02\x09IllSorted"));
    }
    assert_eq!(answer(DIM_LAM, 2000, 40)[0], 3);
}

/// The answer to a definition in which a text with so many variables stands under terms alone, and also with variable `which` bound by `binder`.
fn twice(binder: u64, variables: u64, which: u64) -> Vec<u8> {
    let mut nodes = begin();
    (0..variables).for_each(|k| nodes.extend([vec![0, 64 + k], vec![APP, 1, 2]]));
    let depth = 64 + variables;
    nodes.extend((0..depth).map(|k| vec![if k == 64 + which { binder } else { LAM }, 0, 1]));
    nodes.extend((0..depth).map(|k| vec![LAM, 0, if k == 0 { depth + 1 } else { 1 }]));
    // (an argument is walked before its function)
    nodes.push(vec![APP, depth + 1, 1]);
    send(nodes)
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn a_shared_text_is_tested_under_its_second_scope() {
    for variables in [2, 192, 193, 194, 300] {
        for which in [0, variables - 1] {
            assert_eq!(twice(LAM, variables, which)[0], 0);
            assert!(twice(DIM_LAM, variables, which).starts_with(b"\x02\x09IllSorted"));
        }
    }
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn closed_fields_of_a_record_type_count_as_steps() {
    let mut nodes = begin();
    (0..200).for_each(|k| nodes.extend([vec![0, 400 + k], vec![APP, 2, 1]]));
    for k in 0..600 {
        let fields = [[0, nodes.len() as u64].repeat(299), vec![0, 1]].concat();
        nodes.extend([vec![0, 600 + k], vec![APP, 4 * k + 2, 1]]);
        nodes.extend([[vec![8, 300], fields].concat(), vec![APP, 4, 1]]);
    }
    (0..12).for_each(|_| nodes.extend([vec![LAM, 0, 1], vec![DIM_LAM, 0, 2], vec![APP, 2, 1]]));
    nodes.extend(vec![vec![LAM, 0, 1]; 1200]);
    // (uncounted, it would run on to the limit of bytes)
    assert_eq!(send(nodes)[..2], [3, 2]);
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn a_text_under_terms_alone_is_walked_again_once() {
    let mut nodes = begin();
    (1..200).for_each(|k| nodes.extend([vec![0, 64 + k], vec![APP, 2, 1]]));
    // many nodes that are used once, over that text; beside them a text whose variables lie beyond the ten levels
    nodes.extend((1..=1 << 17).map(|k| vec![APP, 1, k]));
    nodes.push(vec![0, 310]);
    (1..200).for_each(|k| nodes.extend([vec![0, 310 + k], vec![APP, 2, 1]]));
    nodes.push(vec![APP, 400, 1]);
    nodes.extend(vec![vec![LAM, 0, 1]; 300]);
    (0..10).for_each(|_| nodes.extend([vec![LAM, 0, 1], vec![DIM_LAM, 0, 2], vec![APP, 2, 1]]));
    // both are walked first under a dimension
    nodes.push(vec![DIM_LAM, 0, 331]);
    nodes.extend(vec![vec![LAM, 0, 1]; 309]);
    nodes.push(vec![APP, 311, 1]);
    nodes.extend(vec![vec![LAM, 0, 1]; 210]);
    assert_eq!(send(nodes)[0], 0);
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn equal_texts_are_walked_as_one() {
    let mut nodes = begin();
    (1..200).for_each(|k| nodes.extend([vec![0, 64 + k], vec![APP, 2, 1]]));
    // a tree that is spelled out, with equal leaves
    nodes.extend((1..=1 << 16).map(|k| vec![APP, k, k]));
    nodes.extend((1..1 << 16).map(|k| vec![APP, (1 << 16) - k + 1, (1 << 16) - k]));
    (0..12).for_each(|_| nodes.extend([vec![LAM, 0, 1], vec![DIM_LAM, 0, 2], vec![APP, 2, 1]]));
    nodes.extend(vec![vec![LAM, 0, 1]; 270]);
    assert_eq!(send(nodes)[0], 0);
}

/// Whether a data declaration with these parameters, after 1,100 types, is read to its last one, which has a term for a dimension.
fn finds_the_last(mut nodes: Vec<Vec<u64>>, roots: impl Iterator<Item = u64>) -> bool {
    let at = nodes.len() as u64 + 3;
    nodes.extend([vec![0, 64], vec![17], vec![20, 2, 1], vec![30, 1, at - 2]]);
    nodes.extend((0..65).map(|k| vec![if k == 64 { DIM_LAM } else { LAM }, 0, 1]));
    let roots = [2; 1100].into_iter().chain(roots).chain([at + 65, at]);
    let params = Vec::from_iter(roots.flat_map(|k| [0, k]));
    let end = [&[0, 0, 0, params.len() as u64 / 2], &params[..], &[1, 0, 0]].concat();
    ask(2, &nodes, &end).starts_with(b"\x02\x09IllSorted")
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn a_parameter_is_tested_after_a_text_that_holds_it() {
    let (mut nodes, mut nested) = (begin(), Vec::new());
    nodes.push(vec![0, 1070]);
    for _ in 0..1000 {
        (0..400).for_each(|_| nodes.push(vec![APP, nodes.len() as u64 - 2, 1]));
        nested.push(nodes.len() as u64);
        nodes.push(vec![DIM_LAM, 0, 1]);
    }
    assert!(finds_the_last(nodes, nested.into_iter().rev()));
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn wide_parameters_stay_within_the_least_limit_of_bytes() {
    let (mut nodes, mut roots) = (begin(), Vec::new());
    for at in 64..264 {
        nodes.push(vec![0, at]);
        (1..190).for_each(|k| nodes.extend([vec![0, at + k], vec![APP, 2, 1]]));
        roots.push(nodes.len() as u64 - 1);
    }
    // the last of them stands under a dimension too
    roots.insert(0, nodes.len() as u64);
    nodes.push(vec![DIM_LAM, 0, 1]);
    assert!(finds_the_last(nodes, roots.into_iter()));
}

#[test]
#[cfg_attr(miri, ignore = "too long for Miri")]
fn dimensions_count_as_steps_at_each_face() {
    let nodes = [vec![0, 0], vec![17], vec![20, 2, 1], vec![12, 0, 0, 0]];
    let (point, n) = ([0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0], 20_000);
    let path = [vec![0, 0, 0, n], vec![0; n as usize], vec![2 * n]].concat();
    let end = [&[0], &point[..], &path, &[2, 3].repeat(n as usize)].concat();
    assert_eq!(ask(2, &nodes, &end)[..2], [3, 2]);
}
