// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a session derives from a declaration, for prints, hashes and the export, is what the kernel takes it to be.

use antt_terms::globals::Statement;
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{ConRef, SortRef, Tm};

#[test]
fn the_kernel_types_formers_eliminators_and_constructors_so() {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../../fixtures/accept");
    let folders = std::fs::read_dir(root).unwrap();
    let files = folders.flat_map(|it| std::fs::read_dir(it.unwrap().path()).unwrap());
    let files = files.map(|it| it.unwrap().path());
    let files = Vec::from_iter(files.filter(|it| it.extension().is_some_and(|it| it == "antt")));
    let asked = antt_terms::with_large_stack(move |stack| {
        let mut asked = 0;
        for file in files {
            let mut session = antt_elab::session::kernel::core_session(stack);
            let text = std::fs::read_to_string(&file).unwrap();
            session.load(&text).unwrap();
            let (g, ts) = (session.globals(), session.globals().terms());
            let own = |n| {
                let each = |k| ts.level(Level::param(LevelParam(k), 0));
                ts.level_args(&Vec::from_iter((0..n).map(each)))
            };
            for d in g.datas().iter().flatten() {
                let (data, n) = (d.id, d.level_params);
                let mut all = Vec::new();
                for (sort, it) in (0..).zip(&d.sorts) {
                    let s = SortRef { data, sort };
                    all.push((it.formation_ty, ts.add(Tm::DataTy(s, own(n)))));
                    all.push((it.elim_ty, ts.add(Tm::Elim(s, own(n + 1)))));
                }
                for (con, it) in (0..).zip(&d.cons) {
                    all.push((it.ctor_ty, it.ctor_tm));
                    let whole = || ts.add(Tm::PathCon(ConRef { data, con }, own(n)));
                    all.extend(it.path.as_ref().map(|it| (it.fn_ty, whole())));
                }
                let names = d.level_names.iter().map(|it| &**it);
                let names = Vec::from_iter(names.chain(["the motive's"]));
                for (ty, tm) in all {
                    let said = g.judge(&names, Statement::Holds { ty, tm });
                    let of = &d.sorts[0].name;
                    assert!(matches!(said, Ok(Some(_))), "{file:?}, {of}: {said:?}");
                    asked += 1;
                }
            }
        }
        asked
    });
    assert!(asked > 3000, "{asked}");
}
