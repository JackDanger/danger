// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;

#[derive(Default)]
pub struct State {
    /// the large texts that this task has met
    seen: Jotter<()>,
}

impl State {
    pub fn begin_task(&mut self) {
        self.seen.clear()
    }
}

/// Whether the judgment on a text is looked up and kept.
#[inline(always)]
pub fn worth(a: &mut Advice, t: T) -> bool {
    tick(a, 1);
    !(LEVELED..=ELIM).contains(&tag(t))
        && weight(t) >= 40
        && a.check.seen.replace(store::word(t), ()).is_some()
}

#[inline(always)]
pub fn is_constant(t: T) -> bool {
    (DEF..=ELIM).contains(&tag(t))
}

#[inline(always)]
pub fn is_form(t: T) -> bool {
    matches!(tag(t), PI | SUB | SPLIT | LET | DATA1)
}

/// Whether the text is checked and not inferred. No `let` or system stands for a dimension, a cofibration or a proof.
#[inline(always)]
pub fn is_checked(t: T, ty: T) -> bool {
    if matches!(tag(t), LET | SPLIT) {
        match former(ty) {
            DIMT => refuse(EXPECTED_DIMENSION),
            COFT => refuse(EXPECTED_COFIBRATION),
            PRF => refuse(TYPE_MISMATCH),
            _ => {}
        }
    }
    matches!(
        tag(t),
        LAM | LAMP | LET | CON | REC | TUPLE | STAR | ELAM | INS | SPLIT | ABORT | VIN | BOX
    )
}

/// A λ writes the class of its type's domain.
#[inline(always)]
pub fn binder_fits(lam: T, dom: u8) {
    let class = if matches!(dom, DIMT | COFT | PRF) {
        dom
    } else {
        0
    };
    want(
        class
            == if tag(lam) == LAMP {
                PRF
            } else {
                aux(lam) as u8
            },
        EXPECTED_FUNCTION,
    )
}

/// All the dimensions of an extension type are bound at once.
pub fn cube_whole(lam: T, ext: T) {
    want(aux(ext) == 0 || tag(kid(lam, 0)) == ELAM, EXPECTED_PATH)
}

/// The bound on written levels reaches the universe of what a `box` or a `cap` carries.
pub fn writable(univ: T) {
    want(aux(kid(kid(univ, 0), 0)) <= 1 << 24, LEVEL_TOO_LARGE)
}

/// The places of the labels, the least label first.
pub fn order(labels: T) -> Vec<usize> {
    let mut all = Vec::from_iter(0..len(labels));
    all.sort_unstable_by_key(|&i| aux(kid(labels, i)));
    all
}

/// Makes all of `todo` hold. Classes 0 and 1 are the ends, and `2 + i` is index i; `class` leads to the least of equal ones.
fn satisfy(a: &mut Advice, mut todo: Vec<T>, mut class: Vec<usize>) -> Option<Vec<usize>> {
    stack(a);
    tick(a, (todo.len() + class.len()) as u64);
    while let Some(face) = todo.pop() {
        tick(a, 1);
        match tag(face) {
            TOP => {}
            CAND => todo.extend([kid(face, 1), kid(face, 0)]),
            COR => match satisfy(a, [&todo[..], &[kid(face, 0)]].concat(), class.clone()) {
                None => todo.push(kid(face, 1)),
                found => return found,
            },
            CEQ => {
                let [x, y] = [kid(face, 0), kid(face, 1)].map(|r| {
                    let mut x = if tag(r) == BVAR {
                        2 + aux(r) as usize
                    } else {
                        usize::from(tag(r) == I1)
                    };
                    while class[x] != x {
                        x = class[x];
                    }
                    x
                });
                if x + y == 1 {
                    return None;
                }
                class[x.max(y)] = x.min(y);
            }
            _ => return None,
        }
    }
    Some(class)
}

/// Ends for `n` dimensions at which the face of the system `rows` holds. Each row has to be able to hold.
pub fn ends_on(a: &mut Advice, mut face: T, mut rows: T, n: usize) -> Vec<bool> {
    want(loose(face) <= n, EXT_BOUNDARY_SCOPE);
    // (the number of rows, or 0 where the tree shows it: see `load::boundary`)
    let mut left = if matches!(tag(rows), SPLIT | ABORT) {
        aux(rows)
    } else {
        0
    };
    let mut class = Vec::from_iter(0..n + 2);
    while left > 0 || tag(face) != BOT || tag(rows) != ABORT {
        let more = left != 1
            && tag(rows) == SPLIT
            && tag(face) == COR
            && same(kid(face, 0), kid(rows, 0))
            && same(kid(face, 1), kid(rows, 2));
        let found = satisfy(
            a,
            vec![if more { kid(face, 0) } else { face }],
            Vec::from_iter(0..n + 2),
        );
        class = found.unwrap_or_else(|| stop(Stop::No(EXT_BOUNDARY_SCOPE)));
        if !more {
            break;
        }
        (face, rows, left) = (kid(face, 1), kid(rows, 3), left.saturating_sub(1));
    }
    for x in 0..n + 2 {
        class[x] = class[class[x]];
    }
    Vec::from_iter(class[2..].iter().map(|&x| x == 1))
}

/// antt-judge's refusal of an element of the V type `v`, where one of `form` is wanted.
pub fn other_v(v: T, form: T) -> u8 {
    match tag(form) == VTY {
        true if same(kid(v, 0), kid(form, 0)) => ANNOTATION_MISMATCH,
        false if matches!(tag(kid(v, 0)), I0 | I1) => TYPE_MISMATCH,
        _ => EXPECTED_V_TYPE,
    }
}
