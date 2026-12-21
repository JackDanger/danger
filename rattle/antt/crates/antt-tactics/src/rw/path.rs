// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An equation's type, read as a path.

use super::Call;
use super::list::NO_IFF;
use super::open::{Opens, is_own};
use super::told::{STANDS, entry};
use crate::iff::{Converses, End};
use crate::no::{Class, Part};
use crate::written::{How, Written};
use crate::{No, Res, Tc};
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{BlankId, Cx, Tm, Val, View};

/// An equation at all its arguments, some of which may still be blanks.
#[derive(Clone, Copy)]
pub struct Path {
    pub term: Tm,
    /// the type of both ends
    pub at: Val,
    /// the end that is rewritten, and the other
    pub from: Val,
    pub to: Val,
    /// `from` is the right end
    pub right: bool,
    /// the first of several parts that fit was taken
    pub chosen: bool,
    /// a match has found an argument that is a constructor with fields; known only where advice is sought (`Path::was_found`)
    pub found: bool,
}

impl Path {
    /// `term : ty` is equation `k` at all its arguments. A refusal shows the type as the entry states it.
    pub fn of(tc: &mut Tc, call: &mut Call, k: usize, (term, ty): (Tm, Val)) -> Res<Path> {
        let (it, cx) = (&call.list.equations[k], tc.cx);
        let (at, stated) = (it.at, it.entry.ty);
        let mut head = tc.m.force(ty);
        if tc.undetermined(head) {
            tc.give_units();
            head = tc.m.force(ty);
        }
        let tactic = ("tactic", Part::Word(call.tactic));
        if tc.undetermined(head) {
            let (kind, code) = (Kind::RewriteUndetermined, "rw-equation-has-an-unknown-type");
            let mut no = No::new(kind, Class::NotDeterminedYet, code, at);
            no.fields = vec![tactic, ("its_type", Part::Val(cx, ty))];
            no.open = tc.m.blocker(head).map(Ok);
            return Err(no);
        }
        let no = |code| {
            let mut no = No::new(Kind::RewriteNeedsPath, Class::EntryUnusable, code, at);
            no.fields = vec![tactic.clone(), ("its_type", Part::Val(cx, stated))];
            no
        };
        let View::Ext(1, line, _) = tc.m.view(head) else {
            return Err(call.no_path(tc, k, head, no("rw-equation-is-no-path")));
        };
        call.is_determined(tc)?;
        super::kan_goal(tc, call.tactic, call.at_h, call.whole)?;
        let (left, right, at) =
            (tc.ends(head)).ok_or_else(|| no("rw-equation-shows-not-both-ends"))?;
        if tc.m.terms.mentions(line, 0, 1) {
            let (under, i) = tc.m.assume(cx, Val::INTERVAL);
            let dims = tc.m.run_of(&[i]);
            let family = tc.m.family(head, dims);
            if !tc.m.conv_ty(under.depth as usize, family, at) {
                return Err(match tc.first_open(under, family) {
                    Some(open) => call.path_is_open(tc, k, (under, family, "Type"), open),
                    None => no("rw-equation-lies-over-a-line-that-varies"),
                });
            }
        }
        let back = call.goes_back(k);
        let [from, to] = if back { [right, left] } else { [left, right] };
        Ok(Path {
            term,
            at,
            from,
            to,
            right: back,
            chosen: false,
            found: false,
        })
    }

    /// Refuses it if its type, or the end that is rewritten, is open. A hole in that end which computes away does not count.
    pub fn is_determined(&mut self, tc: &mut Tc, call: &Call, k: usize) -> Res {
        let cx = tc.cx;
        if !(tc.is_open(cx, self.at) || tc.is_open(cx, self.from)) {
            return Ok(());
        }
        tc.give_units();
        let shown = tc.open_blanks(self.from);
        if shown.iter().any(|&b| call.list.is_a_hole(tc, b)) {
            let normal = Written::default().of(tc, cx, (self.from, self.at), How::Folded);
            self.from = tc.m.eval_in(cx.env, normal);
        }
        for (it, part) in [(self.at, "Type"), (self.from, "Endpoint")] {
            if let Some(open) = tc.first_open(cx, it) {
                return Err(call.path_is_open(tc, k, (cx, it, part), open));
            }
        }
        Ok(())
    }
}

impl Call {
    /// Says what the type is in place of a path; `end` is its head form under all arguments.
    fn no_path(&self, tc: &mut Tc, k: usize, end: Val, no: Box<No>) -> Box<No> {
        let (it, id) = (&self.list.equations[k], tc.looks.prim().map(|it| it.id));
        let (id, a_function) = (
            id.map(|it| tc.sort_id(it)),
            tc.term_pi(it.entry.ty).is_some(),
        );
        let it_is = match tc.m.view(end) {
            View::Ext(n, ..) => Part::Form("ACube", vec![("dimensions", Part::Number(n.into()))]),
            View::Data(d, sort, ..) if Some((d, sort)) == id => Part::Word("TheIdentityFamily"),
            View::Pi(..) => Part::Word("SomethingElse"),
            _ if a_function => Part::Word("AFunctionType"),
            View::Data(..) => Part::Word("ADataType"),
            _ => Part::Word("SomethingElse"),
        };
        let may_compute = matches!(it_is, Part::Word("AFunctionType"));
        let no = no.with("it_is", it_is);
        tc.has_refused(&no);
        let advice = if tc.ends_in(tc.cx, it.entry.ty) == End::Iff {
            Part::Form(NO_IFF, vec![entry(it.text)])
        } else {
            let named = it.named.filter(|_| may_compute);
            super::to_compute_with(named.map(|d| (it.text, d)))
        };
        no.with("@more", advice)
    }

    /// What is open outside the call is named by the unknown on which it hangs. `first_of` stops at a refusal that shows a waiting recursive call.
    pub fn path_is_open(
        &self,
        tc: &mut Tc,
        k: usize,
        (cx, shown, part): (Cx, Val, &'static str),
        open: Result<BlankId, u32>,
    ) -> Box<No> {
        let what = match part {
            "Type" => "the path's type",
            _ => "the path's endpoint",
        };
        let (it, mut all) = (&self.list.equations[k], Vec::new());
        tc.m.every_open(shown, &mut Default::default(), &mut all);
        let recurs = |b: &(BlankId, For)| b.1 == For::Recursion && all.contains(&Ok(b.0));
        let stands = it.entry.blanks.iter().any(recurs);
        let own = open.is_ok_and(|b| is_own(tc, b));
        let root = (!own && cx.depth == tc.cx.depth).then(|| tc.hangs_on(shown));
        let (open, shown) = root.flatten().unwrap_or((open, shown));
        let code = "rw-path-is-not-determined";
        let mut no = (self.not_determined(code, it.at, (cx, shown, what), open))
            .with("part", Part::Word(part))
            .with("an_end_is_open", Part::Flag(false));
        no.says_little = stands.then_some(STANDS);
        no
    }
}
