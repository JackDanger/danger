//! Shared by the checker and generated C ABI. Keep this module std-only.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub enum Mode {
    Items,
    Fold,
    // Page size, number of per-item stages before the page join.
    ItemPages(usize, usize),
    Pages(usize),
    Packed(usize),
}

#[derive(Clone)]
pub struct Listing {
    pub root: String,
    pub partition: String,
    pub stages: Vec<String>,
    pub mode: Mode,
}

#[derive(Clone)]
enum Input {
    Name(String),
    Output(usize),
}

pub struct Task {
    pub resource: String,
    pub partition: String,
    pub after: Vec<usize>,
    pub level: usize,
    inputs: Vec<Input>,
    children: Vec<usize>,
    pending: usize,
    pub reply: Vec<String>,
    pub produces: bool,
}

pub struct Machine {
    spec: Listing,
    width: u64,
    pub tasks: Vec<Task>,
    ready: BTreeSet<usize>,
    pub active: BTreeSet<usize>,
    completed: usize,
    seen: BTreeSet<(String, String)>,
    survivors: BTreeMap<String, Input>,
}

pub type Result<T> = std::result::Result<T, String>;

pub fn valid(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 1024
        && s != "-"
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"._-/".contains(&b))
}

impl Machine {
    pub fn new(spec: Listing, width: u64) -> Self {
        let mut m = Self {
            spec,
            width,
            tasks: vec![],
            ready: BTreeSet::new(),
            active: BTreeSet::new(),
            completed: 0,
            seen: BTreeSet::new(),
            survivors: BTreeMap::new(),
        };
        m.add(m.spec.root.clone(), "-", vec![], vec![], 0, false)
            .unwrap();
        m
    }

    fn add(
        &mut self,
        resource: String,
        partition: &str,
        after: Vec<usize>,
        inputs: Vec<Input>,
        level: usize,
        produces: bool,
    ) -> Result<usize> {
        let id = self.tasks.len();
        if id >= 1_000_000 {
            return Err("plan exceeds one million nodes".into());
        }
        // New children are installed during a reply, before releasing its edges.
        for &parent in &after {
            self.tasks[parent].children.push(id);
        }
        let pending = after.len();
        self.tasks.push(Task {
            resource,
            partition: partition.into(),
            after,
            level,
            inputs,
            children: vec![],
            pending,
            reply: vec![],
            produces,
        });
        if pending == 0 {
            self.ready.insert(id);
        }
        Ok(id)
    }

    fn prefix(
        &mut self,
        mut parent: usize,
        partition: &str,
        inputs: &[Input],
        stages: usize,
    ) -> Result<usize> {
        for i in 0..stages {
            parent = self.add(
                self.spec.stages[i].clone(),
                partition,
                vec![parent],
                inputs.to_vec(),
                1,
                false,
            )?;
        }
        Ok(parent)
    }

    fn expand(&mut self, listing: usize, partition: &str, names: &[String]) -> Result<()> {
        let mut row: Vec<_> = names.iter().cloned().map(Input::Name).collect();
        let (size, split) = match self.spec.mode {
            Mode::Fold => {
                self.prefix(listing, partition, &row, self.spec.stages.len())?;
                return Ok(());
            }
            Mode::Items => (1, 0),
            Mode::ItemPages(k, split) => (k, split),
            Mode::Pages(k) | Mode::Packed(k) => (k, 0),
        };
        let packed = matches!(self.spec.mode, Mode::Packed(_));
        let mut level = 1;
        while !row.is_empty() {
            if packed && row.len() == 1 {
                self.survivors.insert(partition.into(), row.pop().unwrap());
                break;
            }
            let mut next = vec![];
            for group in row.chunks(size) {
                if packed && group.len() == 1 {
                    next.push(group[0].clone());
                    continue;
                }
                let mut after: Vec<_> = group
                    .iter()
                    .filter_map(|x| match x {
                        Input::Output(id) => Some(*id),
                        _ => None,
                    })
                    .collect();
                if split > 0 {
                    for item in group.chunks(1) {
                        after.push(self.prefix(listing, partition, item, split)?);
                    }
                }
                if after.is_empty() {
                    after.push(listing);
                }
                for i in split..self.spec.stages.len() {
                    let last = i + 1 == self.spec.stages.len();
                    let id = self.add(
                        self.spec.stages[i].clone(),
                        partition,
                        after,
                        group.to_vec(),
                        level,
                        packed && last,
                    )?;
                    after = vec![id];
                }
                if packed {
                    next.push(Input::Output(after[0]));
                }
            }
            row = next;
            level += 1;
        }
        Ok(())
    }

    fn resolve<'a>(&'a self, x: &'a Input) -> &'a str {
        match x {
            Input::Name(n) => n,
            Input::Output(i) => &self.tasks[*i].reply[0],
        }
    }
    pub fn survivors(&self) -> impl Iterator<Item = (&str, &str)> {
        self.survivors
            .iter()
            .map(|(p, x)| (p.as_str(), self.resolve(x)))
    }
    pub fn inputs(&self, id: usize) -> Vec<&str> {
        self.tasks[id]
            .inputs
            .iter()
            .map(|x| self.resolve(x))
            .collect()
    }
    pub fn next_ready(&self) -> Option<usize> {
        if self.active.len() as u64 >= self.width {
            None
        } else {
            self.ready.first().copied()
        }
    }
    pub fn finished(&self) -> bool {
        self.completed == self.tasks.len()
    }
    pub fn start(&mut self, id: usize) -> Result<String> {
        if self.active.len() as u64 >= self.width || !self.ready.remove(&id) {
            return Err(format!("node {id} not ready, repeated or exceeds width"));
        }
        self.active.insert(id);
        let t = &self.tasks[id];
        let inputs = self.inputs(id);
        Ok(format!(
            "{id} {} {} {}",
            t.resource,
            t.partition,
            if inputs.is_empty() {
                "-".into()
            } else {
                inputs.join(",")
            }
        ))
    }

    // A completion is the only point where time can advance. An unused lane
    // with runnable work here witnesses a serial or wave-barrier execution.
    pub fn complete(&mut self, id: usize, reply: &str) -> Result<()> {
        if self.next_ready().is_some() {
            return Err(format!("active: idle lane before completion {id}"));
        }
        if !self.active.remove(&id) {
            return Err(format!("unexpected completion {id}"));
        }
        let mut names: Vec<String> = if reply == "-" {
            vec![]
        } else {
            reply.split(',').map(str::to_owned).collect()
        };
        let t = &self.tasks[id];
        let p = t.partition.clone();
        if t.level != 0 && names.len() != usize::from(t.produces) {
            return Err("wrong reply kind".into());
        }
        for name in &names {
            if !valid(name) || !self.seen.insert((p.clone(), name.clone())) {
                return Err("invalid or duplicate identity".into());
            }
        }
        names.sort_unstable();
        if id == 0 {
            for partition in &names {
                self.add(
                    self.spec.partition.clone(),
                    partition,
                    vec![0],
                    vec![],
                    0,
                    false,
                )?;
            }
        } else if t.level == 0 {
            self.expand(id, &p, &names)?;
        }
        self.tasks[id].reply = names;
        for child in std::mem::take(&mut self.tasks[id].children) {
            self.tasks[child].pending -= 1;
            if self.tasks[child].pending == 0 {
                self.ready.insert(child);
            }
        }
        self.completed += 1;
        Ok(())
    }
}
