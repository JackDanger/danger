# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The faults that run.py plants in a copy of antt's elaborator, and the helper that switches them on.

Each fault is a list of edits (file under the antt tree, the text that stands there, the text that is put for it).
The old text must stand in the file exactly once. There are no line numbers, which any change above would move.
Each edit keeps the old behavior unless the fault's name is in the environment variable ANTT_STATEMENT_FAULTS
(names with commas between them), so one build serves every run.
README.md says how to add a fault and what to do when an old text no longer fits.
"""

SWITCH = "ANTT_STATEMENT_FAULTS"

R, V = "crates/antt-refiner/src/", "crates/antt-values/src/"

# Added at the end of this file of the copy. The product has no such function and reads no such variable.
HELPER_FILE = V + "lib.rs"
HELPER = """
/// Planted by tools/statement-faults/run.py in a copy of the tree: is this planted fault switched on?
pub fn planted(fault: &str) -> bool {
    std::env::var("ANTT_STATEMENT_FAULTS").is_ok_and(|on| on.split(',').any(|f| f == fault))
}

/// For a fault under which antt's built-in texts would not check.
pub static PAST_THE_PRELUDE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
"""

# Planted beside the faults, and always on: it writes a line to standard error when the kernel says no, with
# the place in the text as a byte offset. run.py tells by it who refused a declaration, and reads no message's words.
SAW = "STATEMENT-FAULTS-SAW"
TRACERS = [
    (
        "saw-the-kernel",
        "the kernel has not said yes to a part (Elaborating::put)",
        [
            (
                "crates/antt-elab/src/session/refining.rs",
                "        match said {\n            Ok(true) => Answer::Yes,",
                """        if !matches!(said, Ok(true)) {
            let what = if let What::Question(_) = part.what { "question" } else { "kernel-task" };
            eprintln!("STATEMENT-FAULTS-SAW {what} {}", part.place.start);
        }
        match said {
            Ok(true) => Answer::Yes,""",
            ),
        ],
    ),
]

# name, what the fault is, its edits. "The kernel's question" is a closed statement that the elaborator puts to the kernel.
FAULTS = [
    (
        "ill",
        "the elaborator's own comparison of two types takes a mismatch for a match (meet_or)",
        [
            (
                R + "rules.rs",
                "        let (out, found) = self.coerced_for(cx, at, out, ty, wanted)?;\n",
                """        let (out, found) = self.coerced_for(cx, at, out, ty, wanted)?;
        if antt_values::planted("ill") {
            let site = Site::new(cx, at, Late::Types);
            let refuse = |el: &mut Self, reason| refuse(el.show(cx, wanted), el.show(cx, ty), reason).at(at);
            _ = self.same(site, None, [found, wanted], false, refuse);
            return Ok(out);
        }
""",
            ),
        ],
    ),
    (
        "noL3",
        "no question about dropped text is put to the kernel (ask_dropped)",
        [
            (
                R + "lift.rs",
                "    pub fn ask_dropped(&mut self) -> Res {\n",
                """    pub fn ask_dropped(&mut self) -> Res {
        if antt_values::planted("noL3") {
            self.lifts.owed.clear();
        }
""",
            ),
        ],
    ),
    (
        "b3",
        "the question about every dropped text reads 'Type 0 is a type' (ask_dropped)",
        [
            (
                R + "lift.rs",
                "    pub fn ask_dropped(&mut self) -> Res {\n",
                """    pub fn ask_dropped(&mut self) -> Res {
        if antt_values::planted("b3") {
            let zero = self.m.level_nat(0);
            let universe = self.mk(Node::Type(zero));
            (self.lifts.owed.iter_mut()).for_each(|it| (it.tm, it.ty) = (universe, None));
        }
""",
            ),
        ],
    ),
    (
        "forget",
        "dropped text stays owed, and nobody asks about it (ask_dropped): the last guard is to refuse",
        [
            (
                R + "lift.rs",
                "    pub fn ask_dropped(&mut self) -> Res {\n",
                """    pub fn ask_dropped(&mut self) -> Res {
        if antt_values::planted("forget") && !self.looks.around().prefix.starts_with("Prim") {
            return Ok(());
        }
""",
            ),
        ],
    ),
    (
        "skip",
        "a function's clauses are not checked (check_clauses): the last guard is to refuse",
        [
            (
                R + "matches/clauses.rs",
                "        for &(d, [f, ty]) in stands_for {\n",
                """        if antt_values::planted("skip") && !self.looks.around().prefix.starts_with("Prim") {
            return Ok(());
        }
        for &(d, [f, ty]) in stands_for {
""",
            ),
        ],
    ),
    (
        "drop",
        "a call of 'ign' is written as its last argument, so that the kernel does not see the one before (whole_call)",
        [
            (
                R + "call.rs",
                "        self.hover_head(cx, e, prefix);\n        self.apply(cx, e, prefix, Gives { text, more }, end, want)\n",
                """        self.hover_head(cx, e, prefix);
        let mut it = self.apply(cx, e, prefix, Gives { text, more }, end, want)?;
        if antt_values::planted("drop")
            && let antt_values::Node::App(f, args) = self.m.node(it.out.tm)
            && let (antt_values::Node::Def(d, _), 3) = (self.m.node(f), args.len())
            && (self.looks.name_of(antt_tree::ids::Ref(antt_tree::ids::Table::Def, self.m.outer_id(d.0).1))).ends_with(".ign")
        {
            it.out.tm = args[2];
        }
        Ok(it)
""",
            ),
        ],
    ),
    (
        "c1",
        "a where function's type is its value read back, not its text (where_function)",
        [
            (
                R + "lift.rs",
                "            let goal = self.eval(cx, ty);\n            // (it takes what",
                """            let goal = self.eval(cx, ty);
            let ty = if antt_values::planted("c1") { self.quote(cx, goal) } else { ty };
            // (it takes what""",
            ),
        ],
    ),
    (
        "s1",
        "no question is owed for an entry of a tactic's list (owe_entry)",
        [
            (
                R + "task/mod.rs",
                "    fn owe_entry(&mut self, met: &Met, tm: Tm, ty: Tm, text: TmId) {\n",
                """    fn owe_entry(&mut self, met: &Met, tm: Tm, ty: Tm, text: TmId) {
        if antt_values::planted("s1") {
            return;
        }
""",
            ),
        ],
    ),
    (
        "b4",
        "a λ binder's annotation is not compared with the domain (annotation)",
        [
            (
                R + "lam.rs",
                "            [written.val, dom],\n",
                """            [if antt_values::planted("b4") { dom } else { written.val }, dom],\n""",
            ),
        ],
    ),
    (
        "a1",
        "a blank or an omitted argument is filled with t where 'suc t' was found (Machine::solve, assign)",
        [
            (
                V + "blank.rs",
                "        assert!(!self.is_frozen(id) && self.row(id).value == Val::NONE);\n        let term",
                """        let twisted = self.twisted(value);
        let (value, term) = (twisted, term.filter(|_| twisted == value));
        let term""",
            ),
            (
                V + "blank.rs",
                "    pub fn solve_level(",
                """    pub fn twisted(&mut self, v: Val) -> Val {
        let past = crate::PAST_THE_PRELUDE.load(std::sync::atomic::Ordering::Relaxed);
        if !(past && crate::planted("a1")) || v.flags() & !SYM != 0 {
            return v;
        }
        let head = self.force(v);
        match self.as_con(head).map(|it| it.1.to_vec()).as_deref() {
            Some(&[field]) => field,
            _ => v,
        }
    }

    pub fn solve_level(""",
            ),
            (
                R + "fit.rs",
                "p: usize, v: Val, typed: bool) -> bool {\n",
                """p: usize, v: Val, typed: bool) -> bool {
        let v = self.m.twisted(v);
""",
            ),
            (
                "crates/antt-elab/src/session/prelude.rs",
                "prelude.table.folds = opts.folds;",
                """antt_values::PAST_THE_PRELUDE.store(true, std::sync::atomic::Ordering::Relaxed);
    prelude.table.folds = opts.folds;""",
            ),
        ],
    ),
    (
        "e2",
        "the pass that reads patterns for the statement swaps a constructor's two variable patterns (matches/stated.rs)",
        [
            (
                R + "matches/stated.rs",
                "        let wanted = wanted.fields(el, c);\n        let mut all = el.m.params(ty).to_vec();",
                """        let mut wanted = wanted.fields(el, c);
        let var = |w: &Wanted| matches!(*w, Wanted::Pat(p) if matches!(el.tree[p], Pat::Var(_)));
        if antt_values::planted("e2") && wanted.len() == 2 && wanted.iter().all(var) {
            wanted.swap(0, 1);
        }
        let mut all = el.m.params(ty).to_vec();""",
            ),
        ],
    ),
    (
        "e3",
        "the compiler of matches swaps a constructor's two variable patterns (antt-matches, tree/cases.rs, sort)",
        [
            (
                "crates/antt-matches/src/tree/cases.rs",
                "            let written = spread(s, &st.label, decl, nth, explicit, named, *at)?;",
                """            let mut written = spread(s, &st.label, decl, nth, explicit, named, *at)?;
            // (the crate cannot call the helper)
            if std::env::var("ANTT_STATEMENT_FAULTS").is_ok_and(|on| on.split(',').any(|f| f == "e3"))
                && written.len() == 2
                && (written.iter()).all(|p| matches!(p, Pat::Variable { .. }))
            {
                written.swap(0, 1);
            }""",
            ),
        ],
    ),
    (
        "noCl",
        "the questions about written clauses are not put to the kernel (put_part)",
        [
            (
                R + "items.rs",
                "bytes: Vec<u8>, place: Place) -> Res<bool> {\n",
                """bytes: Vec<u8>, place: Place) -> Res<bool> {
        if what == What::Question(About::Clause) && antt_values::planted("noCl") {
            return Ok(true);
        }
""",
            ),
        ],
    ),
    (
        "v1",
        "the two names of the clause 'konst a b = a', a clause of variables only, are swapped (peel)",
        [
            (
                R + "decl.rs",
                "                Some(Pat::Var(x)) => Called::Var(x),\n",
                """                Some(Pat::Var(x)) if antt_values::planted("v1") && self.own_name(d) == "konst" => {
                    let all = self.tree[clause.pats.unwrap_or_default()].iter().filter_map(|it| match *it {
                        ArgPat::Explicit(p) => match self.tree[p] {
                            Pat::Var(y) if y != x => Some(y),
                            _ => None,
                        },
                        _ => None,
                    });
                    Called::Var(all.last().unwrap_or(x))
                }
                Some(Pat::Var(x)) => Called::Var(x),
""",
            ),
        ],
    ),
]
