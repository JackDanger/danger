// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A named block that is opened again, `mod X {ℓ} {A} a where`.

use super::*;

/// What the first line of a block has bound, and the `unfolding` lines of its parts so far.
pub(super) struct Header<'t> {
    module: crate::build::Module<'t>,
    levels: Vec<TokIx>,
    locals: Vec<Local<'t>>,
    instances_above: Vec<InstanceTold>,
    unfolds: Vec<(Span, GlobalId)>,
}

impl<'a, 't> Scoper<'a, 't> {
    pub(in crate::scope) fn is_a_later_part(&self, name: TokIx) -> bool {
        self.named.parts.get(&name).is_some_and(|it| it.1 > 0)
    }

    /// Whether the names of the block that is named at `name`, which is given up, can be entered.
    pub(in crate::scope) fn has_a_place(&self, name: TokIx) -> bool {
        match self.named.parts.get(&name) {
            Some((k, 1..)) => self.named.all[*k].begun > 0,
            _ => self.check_the_name_of_a_block(name).is_ok(),
        }
    }

    /// The name at the last opening of a block between two of its parts that is `module`, or holds it.
    pub(super) fn is_opened_again_around(&self, module: &str) -> Option<TokIx> {
        let holds = |end: usize| {
            let it = &self.named.all[*self.named.by_module.get(&module[..end])?];
            let last = it.parts.last().map(|it| it.0);
            last.filter(|_| it.open.is_none() && it.begun < it.parts.len())
        };
        let ends = module.match_indices('.').map(|it| it.0);
        ends.chain([module.len()]).find_map(holds)
    }

    /// The declarations of all the parts of the block that is named at `name`.
    pub(in crate::scope) fn all_the_parts(&self, name: TokIx) -> Vec<DeclId> {
        let all = &self.named.all[self.named.parts[&name].0].parts;
        all.iter().flat_map(|it| it.2).copied().collect()
    }

    /// The block that is named at `name` is about to give up what it has bound since there were so many locals, levels and names to unfold.
    pub(in crate::scope) fn keep_the_header(
        &mut self,
        name: TokIx,
        module: crate::build::Module<'t>,
        [locals, levels, unfolds]: [usize; 3],
    ) {
        let place = self.modules.len() as u32;
        let above = self.instances_above.iter().filter(|it| it.0 == place);
        let header = Header {
            module,
            levels: self.levels[levels..].to_vec(),
            locals: self.locals[locals..].to_vec(),
            instances_above: above.cloned().collect(),
            unfolds: self.blocks_unfold.0[unfolds..].to_vec(),
        };
        self.named.all[self.named.parts[&name].0].header = Some(header);
    }

    /// The line that opens the block `it` again, and the names on it.
    fn line_of_names(&self, it: &cst::Decl, public: bool) -> (String, Vec<TokIx>) {
        let cst::Decl::Module {
            name: Some(name),
            levels,
            params,
            again,
            ..
        } = it
        else {
            unreachable!("a named block")
        };
        let levels = levels.iter().map(|it| (Some(it.open), it.names.clone()));
        let mut groups = Vec::from_iter(levels);
        for it in params {
            if let cst::Binder::Typed(it) | cst::Binder::Implicit(it) = it {
                let named = it.names.iter().filter(|it| self.is_name_tok(**it));
                groups.extend(named.map(|name| (Some(it.open), vec![*name])));
            }
        }
        groups.extend(again.iter().filter_map(|it| match it {
            cst::LamBinder::Name(it) => Some((None, vec![*it])),
            cst::LamBinder::Implicit { open, name, .. } => Some((Some(*open), vec![*name])),
            _ => None,
        }));
        let shown = |it: &TokIx| crate::names::shown(self.text(*it));
        let mut line = format!("{}mod {}", if public { "pub " } else { "" }, shown(name));
        for (open, names) in &groups {
            let names = Vec::from_iter(names.iter().map(shown)).join(" ");
            line += &match open.map(|it| self.kind_opened_by(it)) {
                Some(BinderKind::Implicit) => format!(" {}", crate::names::braces(&names)),
                Some(BinderKind::Instance) => format!(" ⦃{names}⦄"),
                _ => format!(" {names}"),
            };
        }
        (line, groups.into_iter().flat_map(|it| it.1).collect())
    }

    /// The block `it`, which has `body`, is opened again. `public`: it is marked so.
    pub(in crate::scope) fn block_goes_on(
        &mut self,
        (name, public): (TokIx, bool),
        (it, body): (&'a cst::Decl, &'a [DeclId]),
        admit: &mut dyn Admit,
    ) -> SResult<Vec<Scoped>> {
        let k = (self.named.parts.get(&name)).map(|it| it.0);
        let first = k.map(|k| &self.named.all[k]);
        let (written, names) = self.line_of_names(it, public);
        let plain = matches!(it, cst::Decl::Module { levels, params, .. }
            if params.is_empty() && levels.iter().all(|it| it.bounds.is_empty()));
        let refused = match first.map(|it| self.line_of_names(it.parts[0].1, it.public).0) {
            Some(line) if plain && line == written || first.is_some_and(|it| it.begun == 0) => None,
            Some(line) => Some(format!(
                "this line opens a block again, so it has the mark of the first and the names of its parameters: write `{line} where`"
            )),
            None => Some(format!(
                "no earlier `mod {} … where` is in this block, so this line cannot open one again. Give the parameters their types, `(x : A)`",
                crate::names::shown(self.text(name))
            )),
        };
        let names = names.into_iter().take_while(|_| refused.is_none());
        let names = Vec::from_iter(names);
        (self.errors).extend(refused.and_then(|it| self.err::<()>(self.span(name), it).err()));
        let Some(header) = k.and_then(|k| self.named.all[k].header.take()) else {
            let because = "refused with a line of its block above";
            let named = (Some(name), body);
            let _ = self.skip_module_body(admit, &mut Vec::new(), named, None, because)?;
            return Ok(Vec::new());
        };
        let place = self.modules.len() as u32;
        self.instances_above.retain(|it| it.0 < place);
        self.instances_above.extend(header.instances_above);
        let (unfolds, noted) = (self.blocks_unfold.0.len(), self.noted_by_a_telescope.len());
        let bases = [self.locals.len(), self.levels.len(), unfolds, noted];
        let frame = self.frame_of_a_named_block(name);
        self.frames.push(frame, &mut self.ops);
        let levels = (header.levels.iter()).map(|it| (self.span(*it), ResKind::LevelParam));
        let named = header.locals.iter().filter(|it| it.name.is_some());
        let sites = levels.chain(named.map(|it| (it.site, ResKind::Local(it.kind))));
        for (at, (site, kind)) in names.into_iter().zip(Vec::from_iter(sites)) {
            self.record(self.span(at), self.site(site), kind);
        }
        for level in header.levels {
            (self.level_places).insert(self.text(level), self.levels.len() as u32);
            self.levels.push(level);
        }
        for local in header.locals {
            self.locals.push(local, &mut self.ops);
        }
        let (lines, taken) = &mut self.blocks_unfold;
        lines.extend(header.unfolds);
        if *taken == unfolds {
            *taken = lines.len();
        }
        let bodies = (Some(name), body, body);
        self.body_of_a_block(header.module, (&[], None), bodies, bases, admit)
    }
}
