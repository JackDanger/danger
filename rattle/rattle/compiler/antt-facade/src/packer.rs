// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Packs terms as a host sends them, one node at a time and each before its children.

use std::collections::HashMap;
use std::collections::HashSet;
use std::mem;
use std::sync::Arc;

use antt_terms::store::FixedState;

use crate::module::Citation;
use crate::module::Module;
use crate::packed::Packed;
use crate::packed::Shared;
use crate::project::Path;
use crate::term::Fields;
use crate::term::Term;

/// No text has this byte.
const END_OF_WORD: u8 = 0xff;

/// Most nodes have been sent before, so it builds a node only the first time.
pub struct Packer {
    shared: Shared<Term>,
    citations: Shared<Citation>,
    paths: Paths,
    seen: Vec<Seen>,
    /// Indices into `seen`. A node that is sent in both ways has two.
    by_spelling: HashMap<Box<[u8]>, usize, FixedState>,
    by_value: HashMap<Arc<Term>, usize, FixedState>,
    /// The next node's words so far, each with its end.
    spelling: Vec<u8>,
    /// The current term's number.
    term: usize,
    nodes: Vec<Arc<Term>>,
    order: Vec<u32>,
    /// What the unclaimed terms cite.
    cited: Vec<Arc<Citation>>,
    finished: Vec<Packed>,
}

/// A node without its children.
struct Seen {
    node: Arc<Term>,
    cited: Box<[Arc<Citation>]>,
    /// The last term that has it, and its index there.
    last: Option<(usize, u32)>,
}

/// One copy of each path that this packer spells, since many nodes name one module.
#[derive(Default)]
struct Paths(HashSet<Path, FixedState>);

impl Paths {
    fn share(&mut self, names: Vec<String>) -> Path {
        let path = Path::new(names);
        if let Some(known) = self.0.get(&path) {
            return known.clone();
        }
        self.0.insert(path.clone());
        path
    }
}

#[derive(Clone, Copy)]
enum Kind {
    Global,
    Local,
    Innermost,
    Variable,
    Number,
    Apply,
    Lambda,
    Pi,
    Let,
    LetInstance,
    RecordType,
    Telescope,
    Record,
    Project,
    Pair,
    OrElse,
    Tactic,
    Cases,
    InstancePi,
    Opened,
    Data,
    Declared,
}

impl Packer {
    /// Its terms are for this module.
    pub fn of(module: &Module) -> Packer {
        Packer {
            shared: module.nodes.clone(),
            citations: module.citations.clone(),
            paths: Paths::default(),
            seen: Vec::new(),
            by_spelling: HashMap::default(),
            by_value: HashMap::default(),
            spelling: Vec::new(),
            term: 0,
            nodes: Vec::new(),
            order: Vec::new(),
            cited: Vec::new(),
            finished: Vec::new(),
        }
    }

    /// Gives the next node a name of its module's path, or of a field.
    pub fn push_word(&mut self, word: &str) {
        self.spelling.extend_from_slice(word.as_bytes());
        self.spelling.push(END_OF_WORD);
    }

    /// For any node, though the methods for each kind are faster. The nodes that follow replace its children.
    pub fn push(&mut self, node: Term) {
        self.refuse_words();
        let index = self.by_value.get(&node).copied().unwrap_or_else(|| {
            let index = self.add(node);
            self.by_value.insert(self.seen[index].node.clone(), index);
            index
        });
        self.append(index);
    }

    /// Ends a term. If its nodes aren't exactly one term's, it reads as one with a `Term::Missing`.
    pub fn finish(&mut self) {
        self.refuse_words();
        let nodes = mem::take(&mut self.nodes);
        self.finished.push(Packed::new(nodes, &self.order));
        self.order.clear();
        self.term += 1;
    }

    pub fn global(&mut self, item: &str) {
        self.named(Kind::Global, item);
    }

    pub fn local(&mut self, level: usize) {
        self.spelled(Kind::Local, level as u128);
    }

    pub fn innermost(&mut self, index: usize) {
        self.spelled(Kind::Innermost, index as u128);
    }

    pub fn variable(&mut self, name: &str) {
        self.named(Kind::Variable, name);
    }

    pub fn number(&mut self, high: u64, low: u64) {
        self.spelled(Kind::Number, u128::from(high) << 64 | u128::from(low));
    }

    pub fn apply(&mut self) {
        self.spelled(Kind::Apply, 0);
    }

    pub fn lambda(&mut self, name: &str) {
        self.named(Kind::Lambda, name);
    }

    pub fn pi(&mut self, name: &str) {
        self.named(Kind::Pi, name);
    }

    pub fn let_in(&mut self, name: &str) {
        self.named(Kind::Let, name);
    }

    pub fn let_instance(&mut self) {
        self.spelled(Kind::LetInstance, 0);
    }

    pub fn record_type(&mut self) {
        self.spelled(Kind::RecordType, 0);
    }

    pub fn telescope(&mut self) {
        self.spelled(Kind::Telescope, 0);
    }

    pub fn record(&mut self) {
        self.spelled(Kind::Record, 0);
    }

    pub fn project(&mut self, field: &str) {
        self.named(Kind::Project, field);
    }

    pub fn pair(&mut self) {
        self.spelled(Kind::Pair, 0);
    }

    pub fn or_else(&mut self) {
        self.spelled(Kind::OrElse, 0);
    }

    pub fn tactic(&mut self, name: &str) {
        self.named(Kind::Tactic, name);
    }

    /// The first so many words are the module's path.
    pub fn cases(&mut self, path_length: usize) {
        self.spelled(Kind::Cases, path_length as u128);
    }

    pub fn instance_pi(&mut self, name: &str) {
        self.named(Kind::InstancePi, name);
    }

    pub fn opened(&mut self) {
        self.spelled(Kind::Opened, 0);
    }

    pub fn data(&mut self) {
        self.spelled(Kind::Data, 0);
    }

    pub fn declared(&mut self) {
        self.spelled(Kind::Declared, 0);
    }

    /// Sends a term that is whole already.
    pub(crate) fn push_whole(&mut self, term: Term) {
        let mut pending = vec![term];
        while let Some(mut node) = pending.pop() {
            let first = pending.len();
            pending.extend(node.children_mut().map(mem::take));
            pending[first..].reverse();
            self.push(node);
        }
        self.finish();
    }

    /// The two finished terms, and the items that they cite, in order. Both are missing unless there are two.
    pub(crate) fn take_pair(&mut self) -> (Packed, Packed, Vec<Arc<Citation>>) {
        let [first, second] = mem::take(&mut self.finished).try_into().unwrap_or_default();
        let mut cited = mem::take(&mut self.cited);
        cited.sort_unstable();
        cited.dedup();
        (first, second, cited)
    }

    /// Words that no node took spoil the term.
    fn refuse_words(&mut self) {
        if !self.spelling.is_empty() {
            self.spelling.clear();
            self.push(Term::Missing);
        }
    }

    fn named(&mut self, kind: Kind, name: &str) {
        self.push_word(name);
        self.spelled(kind, 0);
    }

    /// The number and the kind have fixed sizes, so nodes that are spelled alike are equal.
    fn spelled(&mut self, kind: Kind, number: u128) {
        let end = self.spelling.len();
        self.spelling.extend_from_slice(&number.to_le_bytes());
        self.spelling.push(kind as u8);

        let known = self.by_spelling.get(&self.spelling[..]).copied();
        let index = known.unwrap_or_else(|| {
            let node = node_of(kind, number, words_of(&self.spelling[..end]), &mut self.paths);
            let index = self.add(node);
            self.by_spelling.insert(self.spelling[..].into(), index);
            index
        });
        self.spelling.clear();
        self.append(index);
    }

    fn add(&mut self, node: Term) -> usize {
        let cited = citations_of(&node).into_iter();
        self.seen.push(Seen {
            cited: cited.map(|it| self.citations.share(it)).collect(),
            node: self.shared.share(node),
            last: None,
        });
        self.seen.len() - 1
    }

    fn append(&mut self, index: usize) {
        let seen = &mut self.seen[index];
        let own = match seen.last {
            Some((term, own)) if term == self.term => own,
            _ => {
                let own = self.nodes.len().try_into();
                let own = own.expect("an index fits in 32 bits");
                seen.last = Some((self.term, own));
                self.nodes.push(seen.node.clone());
                self.cited.extend(seen.cited.iter().cloned());
                own
            }
        };
        self.order.push(own);
    }
}

fn words_of(spelling: &[u8]) -> Vec<String> {
    let words = spelling.split_inclusive(|byte| *byte == END_OF_WORD);
    let text = |word: &[u8]| String::from_utf8_lossy(&word[..word.len() - 1]).into_owned();
    words.map(text).collect()
}

fn node_of(kind: Kind, number: u128, mut words: Vec<String>, paths: &mut Paths) -> Term {
    let child = Box::<Term>::default;
    let fields = |names: Vec<String>| {
        let mut fields = Fields::default();
        for name in &names {
            fields.push(name, Term::Missing);
        }
        fields
    };
    let last = |words: &mut Vec<String>| words.pop().unwrap_or_default();

    match kind {
        Kind::Global => {
            let item = last(&mut words);
            Term::Global(paths.share(words), item)
        }
        Kind::Local => Term::Local(number as usize),
        Kind::Innermost => Term::Innermost(number as usize),
        Kind::Variable => Term::Variable(last(&mut words)),
        Kind::Number => Term::Number(number),
        Kind::Apply => Term::Apply(child(), child()),
        Kind::Lambda => Term::Lambda(last(&mut words), child()),
        Kind::Pi => Term::Pi(last(&mut words), child(), child()),
        Kind::Let => Term::Let(last(&mut words), child(), child()),
        Kind::LetInstance => Term::LetInstance(child(), child()),
        Kind::RecordType => Term::RecordType(fields(words)),
        Kind::Telescope => Term::Telescope(fields(words)),
        Kind::Record => Term::Record(fields(words)),
        Kind::Project => Term::Project(child(), last(&mut words)),
        Kind::Pair => Term::Pair(child(), child()),
        Kind::OrElse => Term::OrElse(child(), child()),
        Kind::Tactic => {
            let name = last(&mut words);
            Term::Tactic(name, fields(words))
        }
        Kind::Cases => {
            let constructors = words.split_off(words.len().min(number as usize));
            Term::Cases(paths.share(words), fields(constructors))
        }
        Kind::InstancePi => Term::InstancePi(last(&mut words), child(), child()),
        Kind::Opened => Term::Opened(child()),
        Kind::Data => Term::Data(fields(words)),
        Kind::Declared => Term::Declared(fields(words)),
    }
}

fn citations_of(node: &Term) -> Vec<Citation> {
    match node {
        Term::Global(module, item) => vec![(module.clone(), item.clone(), None)],
        Term::GlobalAt(module, item, levels) => {
            vec![(module.clone(), item.clone(), Some(levels.clone()))]
        }
        Term::Cases(module, Fields(cases)) => {
            let cite = |(name, _): &(String, Term)| (module.clone(), name.clone(), None);
            cases.iter().map(cite).collect()
        }
        Term::Local(_)
        | Term::Innermost(_)
        | Term::Variable(_)
        | Term::Number(_)
        | Term::Apply(..)
        | Term::Lambda(..)
        | Term::Pi(..)
        | Term::Let(..)
        | Term::LetInstance(..)
        | Term::RecordType(_)
        | Term::Telescope(_)
        | Term::Record(_)
        | Term::Project(..)
        | Term::Pair(..)
        | Term::OrElse(..)
        | Term::Snippet(_)
        | Term::Tactic(..)
        | Term::Universe(_)
        | Term::UniverseAboveLevel(_)
        | Term::UniverseAt(_)
        | Term::LevelNumber(_)
        | Term::UniverseOfBody
        | Term::OwnUniverse
        | Term::UniverseAboveBothLevels
        | Term::InstancePi(..)
        | Term::Opened(_)
        | Term::Data(_)
        | Term::Declared(_)
        | Term::Missing => Vec::new(),
    }
}
