# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The faults that run.py plants in a copy of antt's compiler of matches, and the helper that switches them on.

Every edit is (file under the antt tree, the text that stands there, the text that is put for it).
The old text must stand in the file exactly once when its turn comes. There are no line numbers, which any change above would move.
All the edits are made at once. Each keeps the old behavior unless a fault's name is in the environment variable
ANTT_MATCH_FAULTS (names with commas between them), so one build serves every run.
README.md says how to add a fault and what to do when an old text no longer fits.
"""

SWITCH = "ANTT_MATCH_FAULTS"

# Added at the end of this file of the copy. The product has no such function and reads no such variable.
HELPER_FILE = "crates/antt-matches/src/lib.rs"
HELPER = """
/// Planted by tools/match-faults/run.py in a copy of the tree: is this planted fault switched on?
pub fn planted(fault: &str) -> bool {
    std::env::var("ANTT_MATCH_FAULTS").is_ok_and(|on| on.split(',').any(|f| f == fault))
}
"""

# (name, whether the compiled function is WRONG under it, what it is, where).
# Under a fault that leaves the function right, a refusal is a false alarm.
FAULTS = [
    (
        "m1t",
        True,
        "a constructor's two variable patterns are swapped, in the tree alone",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m1",
        True,
        "the same in the tree and in the oracle's walk, which sorts by the same function",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m1p",
        True,
        "the same one step earlier, where the tree, an indirect slot and the walk all come",
        "antt-matches: tree/cases.rs, spread",
    ),
    (
        "m2t",
        True,
        "a case takes the clauses of another constructor (both with no field), in the tree alone",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m2",
        True,
        "the same in the tree and in the walk",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m3",
        True,
        "a recursive call is served by the hypothesis of another recursive field",
        "antt-matches: rec/serve.rs",
    ),
    (
        "m4",
        True,
        "a call two constructors down is served one constructor higher",
        "antt-matches: rec/serve.rs",
    ),
    (
        "m5",
        True,
        "an argument before the one recursed on: the entry's own value, not what the call writes",
        "antt-matches: rec/serve.rs",
    ),
    (
        "m5a",
        True,
        "the same at an argument after the one recursed on",
        "antt-matches: rec/serve.rs",
    ),
    (
        "m6t",
        True,
        "a solved variable's slot gets another variable of its type, in the tree alone",
        "antt-matches: unify/solve.rs",
    ),
    (
        "m6",
        True,
        "the same in the tree and in the walk",
        "antt-matches: unify/solve.rs",
    ),
    (
        "m7",
        True,
        "in a block, a sibling's call is served by the other member's component",
        "antt-matches: rec/serve.rs",
    ),
    (
        "m8t",
        True,
        "a path constructor's two dimensions are swapped, in the tree alone",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m8",
        True,
        "the same in the tree and in the walk",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m9",
        True,
        "under a written motive a constructor with no field takes the case of another",
        "antt-matches: elim.rs, cases_of",
    ),
    (
        "m10",
        True,
        "a call may change what an enclosing hypothesis is about",
        "antt-matches: rec/serve.rs",
    ),
    (
        "mL",
        False,
        "what a split variable's slot holds has the constructor's two fields in the other order",
        "antt-matches: split.rs",
    ),
    (
        "s1",
        False,
        "the term of an elim expression with a nested pattern is ascribed its type, so that it has another shape",
        "antt-refiner: matches/drive.rs, form_at",
    ),
    (
        "k1",
        True,
        "of two copies that match a case, the later takes it",
        "antt-matches: tree/column.rs",
    ),
    (
        "g1a",
        True,
        "two names of one type stand for each other's slot, where the body is read alone",
        "antt-refiner: matches/drive.rs, at_a_leaf",
    ),
    (
        "g1b",
        True,
        "the same in what is kept for the check too",
        "antt-refiner: matches/drive.rs, at_a_leaf",
    ),
    (
        "g1c",
        True,
        "the same in the declaration's first copy of a catch-all alone",
        "antt-refiner: matches/drive.rs, at_a_leaf",
    ),
    (
        "g1d",
        True,
        "the same in its second alone",
        "antt-refiner: matches/drive.rs, at_a_leaf",
    ),
    (
        "g5",
        True,
        "in the cases that bind a name, of an elim expression in the declaration's second copy of a catch-all, the last two names from around it stand for each other",
        "antt-refiner: matches/drive.rs, at_a_leaf",
    ),
    (
        "g2",
        True,
        "a where function is applied to its spine with two entries of one type exchanged",
        "antt-refiner: lift.rs, where_head",
    ),
    (
        "g3",
        True,
        "two of a served call's arguments, of one type, are exchanged",
        "antt-refiner: matches/calls.rs, served",
    ),
    (
        "g4",
        True,
        "in a block of two functions each name means the other function",
        "antt-refiner: matches/calls.rs, being_compiled and calls_in",
    ),
]

R = "crates/antt-refiner/src/"

EDITS = [
    (
        "crates/antt-matches/src/tree/column.rs",
        r"""    let mut matched = false;
""",
        r"""    // FAULT k1
    if crate::planted("k1")
        && let [a, b, ..] = &alive[..]
        && [a, b].iter().all(|a| a.is_a_copy() && a.open.is_empty())
    {
        alive.swap(0, 1);
    }
    let mut matched = false;
""",
    ),
    # (m6 writes a slot's value from another module)
    (
        "crates/antt-matches/src/state.rs",
        "pub struct Carried<T: Types> {\n    value: T::V,",
        "pub struct Carried<T: Types> {\n    pub value: T::V,",
    ),
    (
        "crates/antt-matches/src/tree/cases.rs",
        r"""    Ok(parts
""",
        r"""    let mut all: Vec<Pat<S::T>> = parts
""",
    ),
    (
        "crates/antt-matches/src/tree/cases.rs",
        r"""        .collect())
""",
        r"""        .collect();
    // FAULT m1p: a constructor's two variable patterns are swapped, here, where the tree, 4.7 and the oracle's walk all come.
    if crate::planted("m1p")
        && all.len() == 2
        && all.iter().all(|p| matches!(p, Pat::Variable { .. }))
    {
        all.swap(0, 1);
    }
    Ok(all)
""",
    ),
    (
        "crates/antt-matches/src/tree/cases.rs",
        r"""    let names_c =
        |pat: &Pat<S::T>| matches!(pat, Pat::Con { cons, .. } if cons.contains(&decl.con));
""",
        r"""    // The faults m1t, m2t, m8t are in the tree alone; m1, m2, m8 are the same in the tree and in the oracle's walk, which sorts by this function too.
    let in_the_tree = !st.nothing_leaves();
    // FAULT m2t, m2: at a constructor with no field the case takes the clauses of ANOTHER constructor with no field.
    let wrong_case = (crate::planted("m2t") && in_the_tree) || crate::planted("m2");
    let bare = decl.fields.is_empty() && decl.dims == 0;
    let names_c = |pat: &Pat<S::T>| match pat {
        Pat::Con {
            cons,
            explicit,
            named,
            ..
        } if wrong_case && bare && explicit.is_empty() && named.is_empty() => {
            !cons.contains(&decl.con)
        }
        Pat::Con { cons, .. } => cons.contains(&decl.con),
        _ => false,
    };
""",
    ),
    (
        "crates/antt-matches/src/tree/cases.rs",
        r"""            let written = spread(s, &st.label, decl, nth, explicit, named, *at)?;
""",
        r"""            let mut written = spread(s, &st.label, decl, nth, explicit, named, *at)?;
            // FAULT m1t, m1: a constructor's two variable patterns are swapped. FAULT m8t, m8: a path constructor's two dimensions.
            let two_names =
                written.len() == 2 && (written.iter()).all(|p| matches!(p, Pat::Variable { .. }));
            if ((crate::planted("m1t") && in_the_tree) || crate::planted("m1")) && two_names {
                written.swap(0, 1);
            }
            if ((crate::planted("m8t") && in_the_tree) || crate::planted("m8")) && decl.dims == 2 {
                let n = written.len();
                written.swap(n - 2, n - 1);
            }
""",
    ),
    (
        "crates/antt-matches/src/split.rs",
        r"""        .collect();
    let whole = s.con(decl.con, &p.data.levels, &ps, &with_dims);
""",
        r"""        .collect();
    // FAULT mL: what x's slot holds, and what is put for x, has c's two fields in the other order.
    let mut with_dims = with_dims;
    if crate::planted("mL") && with_dims.len() == 2 && dims.is_empty() {
        with_dims.swap(0, 1);
    }
    let whole = s.con(decl.con, &p.data.levels, &ps, &with_dims);
""",
    ),
    (
        "crates/antt-matches/src/rec/serve.rs",
        r"""        (true, [_, ..]) => row(record, Part::Below),
""",
        r"""        (true, [_, ..]) => row(record, Part::Below),
        // FAULT m3: the hypothesis of ANOTHER recursive field. (Not where the node's telescope has a cube: the prelude's own ∥∥₁_rec would fall, at a face.)
        (false, [down])
            if crate::planted("m3") && record.telescope.iter().all(|p| p.cube.is_none()) =>
        {
            (record.telescope.iter())
                .find(|p| matches!(p.part, Part::Hypothesis(k) if k != down.field))
                .or_else(|| row(record, Part::Hypothesis(down.field)))
        }
""",
    ),
    (
        "crates/antt-matches/src/rec/serve.rs",
        r"""        let last = entry.steps.len() - 1;
        for (j, down) in entry.steps.iter().enumerate() {
""",
        r"""        // FAULT m4: a call two constructors down or more is served one constructor higher.
        let steps = match crate::planted("m4") && entry.steps.len() > 1 {
            true => &entry.steps[..entry.steps.len() - 1],
            false => &entry.steps[..],
        };
        let last = steps.len() - 1;
        for (j, down) in steps.iter().enumerate() {
""",
    ),
    (
        "crates/antt-matches/src/rec/serve.rs",
        r"""        pr = s.proj_nth(pr, j);
""",
        r"""        // FAULT m7: the other member's component.
        pr = s.proj_nth(pr, if crate::planted("m7") { j ^ 1 } else { j });
""",
    ),
    (
        "crates/antt-matches/src/rec/serve.rs",
        r"""                spine.push(s.quote(*value)?);
""",
        r"""                // FAULT m5: the entry's own present value, and not what the call has there.
                // FAULT m5a: the same at an argument AFTER the one that is recursed on.
                let fault = if present.part == Part::Reach { "m5" } else { "m5a" };
                let value = if crate::planted(fault) {
                    present.held.read(s, trail)?.0
                } else {
                    *value
                };
                spine.push(s.quote(value)?);
""",
    ),
    (
        "crates/antt-matches/src/rec/serve.rs",
        r"""    let trail = &nodes.label.trail;
    let then =""",
        r"""    // FAULT m10: nothing is asked.
    if crate::planted("m10") {
        return Ok(None);
    }
    let trail = &nodes.label.trail;
    let then =""",
    ),
    (
        "crates/antt-matches/src/unify/solve.rs",
        r"""    let puts = vec![(w, other.witness()), (q, refl)];
""",
        r"""    let puts = vec![(w, other.witness()), (q, refl)];
    let slot_of_w = st.label.slot_of(w);
""",
    ),
    (
        "crates/antt-matches/src/unify/solve.rs",
        r"""    let again = st.asked(again, s, carrying, &[], hand.at)?;
""",
        r"""    let again = st.asked(again, s, carrying, &[], hand.at)?;
    // FAULT m6t (in the tree alone), m6 (in the tree and in the oracle's walk): w's slot gets the LAST variable of Δ, and not a.
    if (crate::planted("m6t") && !st.nothing_leaves()) || crate::planted("m6") {
        let last = (st.delta.iter().rev()).find_map(|e| e.as_variable().map(|v| v.bound.value));
        if let (Some(slot), Some(z)) = (slot_of_w, last) {
            st.label.row_mut(slot).held.value = z;
        }
    }
""",
    ),
    (
        "crates/antt-matches/src/elim.rs",
        r"""            let nth = declared.picks(position, cons)?;
""",
        r"""            // FAULT m9: under a written motive a constructor with no field takes the case of another with none.
            let (nth, at, _) = declared.pick(cons)?;
            let bare = |k: usize| declared.cons[k].fields.is_empty() && declared.cons[k].dims == 0;
            let several = (0..declared.cons.len()).filter(|k| bare(*k)).count() > 1;
            let taken = match crate::planted("m9") && several && bare(at) && bare(position) {
                true => at != position,
                false => at == position,
            };
            let nth = taken.then_some(nth)?;
""",
    ),
    (
        R + "matches/drive.rs",
        "        let (mut cx, lets) = self.with_names(cx, &leaf.names)?;\n",
        """        let text = !self.el.looks.around().prefix.starts_with("Prim");
        let planted = |fault| text && antt_matches::planted(fault);
        let mut leaf = leaf;
        let copy = match leaf.covers.is_empty() {
            true => self.el.ambient(cx).copy,
            false => { self.el.told.copies += 1; self.el.told.copies }
        };
        let mut cx = self.el.with_ambient(cx, |it| it.copy = copy);
        if planted("g1b") || planted("g1c") && copy == 1 || planted("g1d") && copy == 2 {
            leaf.names = self.exchanged(&leaf.names);
        }
        if planted("g5") && copy == 2 && self.text.local && !leaf.names.is_empty() {
            let mut all = Vec::new();
            for (x, named, _) in self.el.names_of(cx) {
                if let Some(x) = x.filter(|x| all.iter().all(|it: &(_, _)| it.0 != *x)) { all.push((x, named)); }
            }
            if let [(a, at_a), (b, at_b), ..] = all[..] {
                cx = self.el.rename(cx, a, at_b);
                cx = self.el.rename(cx, b, at_a);
            }
        }
        let stand = if planted("g1a") { self.exchanged(&leaf.names) } else { leaf.names.clone() };
        let (mut cx, lets) = self.with_names(cx, &stand)?;
""",
    ),
    (
        R + "matches/drive.rs",
        "    pub fn at_a_leaf(",
        """    fn exchanged(&mut self, names: &[LeafName<K>]) -> Vec<LeafName<K>> {
        let mut out = names.to_vec();
        for i in 0..out.len() {
            for j in i + 1..out.len() {
                if let (Some(a), Some(b)) = (out[i].ty, out[j].ty)
                    && matches!(self.converts(None, a.val, b.val), Ok(true))
                {
                    let (value, own) = (out[i].value, out[i].own);
                    (out[i].value, out[i].own) = (out[j].value, out[j].own);
                    (out[j].value, out[j].own) = (value, own);
                    return out;
                }
            }
        }
        out
    }

    pub fn at_a_leaf(""",
    ),
    (
        R + "matches/drive.rs",
        "                self.compiled_form(checked, tm);\n",
        """                let tm = match !self.looks.around().prefix.starts_with("Prim") && antt_matches::planted("s1") {
                    true => { let ty = self.quote(cx, goal.ty); self.mk(Node::The(ty, tm)) }
                    false => tm,
                };
                self.compiled_form(checked, tm);
""",
    ),
    (
        R + "lift.rs",
        "        let there = self.m.outer(cx.k, it.cx.depth()).env;\n",
        """        let mut it = it;
        if antt_matches::planted("g2") && let Node::App(f, args) = self.m.node(it.tm) {
            let (mut args, depth) = (args.to_vec(), it.cx.depth());
            let ty = |el: &mut Self, a| { let x = el.m.terms.var(a)?; let ty = el.m.type_at(cx.k, depth - 1 - x); Some(el.quote(cx, ty)) };
            'pairs: for a in 0..args.len() {
                for b in a + 1..args.len() {
                    if let (Some(s), Some(t)) = (ty(self, args[a]), ty(self, args[b])) && s == t {
                        args.swap(a, b);
                        break 'pairs;
                    }
                }
            }
            it.tm = self.m.out().app(f, &args);
        }
        let there = self.m.outer(cx.k, it.cx.depth()).env;
""",
    ),
    (
        R + "matches/calls.rs",
        "        let given = self.arguments(call, tm)?;\n        let applied",
        """        let mut given = self.arguments(call, tm)?;
        if antt_matches::planted("g3") {
            'pairs: for a in (0..given.args.len()).rev() {
                for b in (0..a).rev() {
                    if matches!(self.converts(None, given.args[a].ty.val, given.args[b].ty.val), Ok(true)) {
                        given.args.swap(a, b);
                        break 'pairs;
                    }
                }
            }
        }
        let applied""",
    ),
    (
        R + "matches/calls.rs",
        "        members.iter().find(|it| it.decl == d).map(|it| it.level)\n",
        """        if antt_matches::planted("g4") && members.len() == 2 && members.iter().any(|it| it.decl == d) {
            return members.iter().find(|it| it.decl != d).map(|it| it.level);
        }
        members.iter().find(|it| it.decl == d).map(|it| it.level)
""",
    ),
    (
        R + "matches/calls.rs",
        "FunctionId(f as u32));\n",
        """FunctionId(if antt_matches::planted("g4") && members.len() == 2 { 1 - f as u32 } else { f as u32 }));\n""",
    ),
    (
        R + "matches/clauses.rs",
        "        let (rows, mut equations) = (",
        """        if std::env::var_os("ANTT_MATCH_NOBODY").is_some() {
            return Ok(());
        }
        let (rows, mut equations) = (""",
    ),
    (
        R + "matches/clauses.rs",
        "    pub fn holds_as_it_stands(&mut self, form: T, since: usize) {\n",
        """    pub fn holds_as_it_stands(&mut self, form: T, since: usize) {
        if std::env::var_os("ANTT_MATCH_NOBODY").is_some() {
            return;
        }
""",
    ),
    (
        R + "matches/clauses.rs",
        "        all.sort_by_key(function);\n",
        """        if std::env::var_os("ANTT_MATCH_NOBODY").is_some() {
            return Ok(());
        }
        all.sort_by_key(function);
""",
    ),
    (
        R + "matches/again.rs",
        "    pub fn read_again(&mut self, all: Vec<First>) -> Res {\n",
        """    pub fn read_again(&mut self, all: Vec<First>) -> Res {
        if std::env::var_os("ANTT_MATCH_NOBODY").is_some() {
            return Ok(());
        }
""",
    ),
    # (both readings serve a call alike, and this assertion is their guard)
    (
        R + "matches/calls.rs",
        "            head == self.m.terms.var(self.spine(tm).0),\n",
        """            std::env::var_os("ANTT_MATCH_NOBODY").is_some() || head == self.m.terms.var(self.spine(tm).0),\n""",
    ),
]
