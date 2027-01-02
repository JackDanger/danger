//! Shared by the checker and generated C ABI. Keep this module std-only.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub enum Mode {
    Items,
    Fold,
    // Page size, number of per-item stages before the page join.
    ItemPages(usize, usize),
    Pages(usize),
    Segments,
    // Number of per-item stages before each reply-defined segment join.
    ItemSegments(usize),
    Packed(usize),
}

impl Mode {
    pub fn is_segmented(self) -> bool {
        matches!(self, Mode::Segments | Mode::ItemSegments(_))
    }

    pub fn supports_hold(self) -> bool {
        matches!(self, Mode::Items) || self.is_segmented()
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Hold {
    pub limit: u64,
    pub capacity: u64,
    pub blocked: u64,
    pub pool: u64,
}

#[derive(Clone)]
pub struct Listing {
    pub root: String,
    pub partition: String,
    pub stages: Vec<String>,
    pub mode: Mode,
    pub hold: Option<Hold>,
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
    // Partition listing ID -> number of unfinished requests (including listing).
    held: BTreeMap<usize, usize>,
    pub installs: BTreeSet<usize>,
    seen: BTreeSet<(String, String)>,
    survivors: BTreeMap<String, Input>,
    /// Lanes that other statements and users hold, of the `capacity` they share.
    pub others: u64,
    /// How many requests of each resource have started: what a claim's `work[R]` counts.
    started: BTreeMap<String, u64>,
}

pub type Result<T> = std::result::Result<T, String>;

pub fn valid(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 1024
        && s != "-"
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"._-/".contains(&b))
}

pub fn parse_segment_item(s: &str) -> Result<(&str, &str)> {
    let (seg, item) = s.split_once(':').ok_or("expected segment:item entry")?;
    if !valid(seg) || !valid(item) {
        return Err("invalid segment or item identity".into());
    }
    Ok((seg, item))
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
            held: BTreeMap::new(),
            installs: BTreeSet::new(),
            seen: BTreeSet::new(),
            survivors: BTreeMap::new(),
            others: 0,
            started: BTreeMap::new(),
        };
        let _ = m.add(m.spec.root.clone(), "-", vec![], vec![], 0, false);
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
            Mode::Segments | Mode::ItemSegments(_) => return Ok(()),
        };
        let packed = matches!(self.spec.mode, Mode::Packed(_));
        let mut level = 1;
        while !row.is_empty() {
            if packed && row.len() == 1 {
                if let Some(survivor) = row.pop() {
                    self.survivors.insert(partition.into(), survivor);
                }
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

    fn expand_segments(
        &mut self,
        listing: usize,
        partition: &str,
        pairs: &[(String, String)],
    ) -> Result<()> {
        if pairs.is_empty() {
            return Ok(());
        }
        let split = match self.spec.mode {
            Mode::ItemSegments(n) => n,
            Mode::Segments => 0,
            _ => return Ok(()),
        };
        for group in pairs.chunk_by(|a, b| a.0 == b.0) {
            let inputs: Vec<Input> = group
                .iter()
                .map(|(s, it)| Input::Name(format!("{s}:{it}")))
                .collect();
            let mut after = Vec::new();
            if split > 0 {
                for item in inputs.chunks(1) {
                    after.push(self.prefix(listing, partition, item, split)?);
                }
            } else {
                after.push(listing);
            }
            for i in split..self.spec.stages.len() {
                let id = self.add(
                    self.spec.stages[i].clone(),
                    partition,
                    after,
                    inputs.clone(),
                    1,
                    false,
                )?;
                after = vec![id];
            }
        }
        Ok(())
    }

    /// How many requests of `resource` have started. The emitted runtime's cost monitor reads it;
    /// the checker counts the task graph instead.
    #[allow(dead_code)]
    pub fn started(&self, resource: &str) -> u64 {
        self.started.get(resource).copied().unwrap_or(0)
    }

    /// What the listings so far make the plan's cardinalities: `p` partitions, `n` items, the
    /// mode's unit (`n`, `p`, `pages`, `segments` or `groups`), and `levels` when packed. Counted
    /// from the listings' replies, apart from the task graph, as a claim reads them.
    pub fn parameters(&self) -> BTreeMap<&'static str, u64> {
        let (size, unit) = match self.spec.mode {
            Mode::Items => (1, "n"),
            Mode::Fold => (0, "p"),
            Mode::ItemPages(k, _) | Mode::Pages(k) => (k, "pages"),
            Mode::Segments | Mode::ItemSegments(_) => (0, "segments"),
            Mode::Packed(k) => (k, "groups"),
        };
        let p = self.tasks.first().map_or(0, |t| t.reply.len());
        let (mut n, mut units, mut levels) = (0usize, 0usize, 0u64);
        for listing in self.tasks.iter().skip(1).take(p) {
            let mut count = listing.reply.len();
            n += count;
            match self.spec.mode {
                Mode::Packed(_) => {
                    let mut depth = 0;
                    while count > 1 {
                        units += count / size + usize::from(count % size > 1);
                        count = count.div_ceil(size);
                        depth += 1;
                    }
                    levels = levels.max(depth);
                }
                Mode::Fold => units += 1,
                Mode::Segments | Mode::ItemSegments(_) => {
                    let segs: BTreeSet<&str> = listing.reply.iter().filter_map(|e| e.split_once(':').map(|(s, _)| s)).collect();
                    units += segs.len();
                }
                _ => units += count.div_ceil(size),
            }
        }
        let mut out = BTreeMap::from([("p", p as u64), ("n", n as u64)]);
        out.insert(unit, units as u64);
        if matches!(self.spec.mode, Mode::Packed(_)) {
            out.insert("levels", levels);
        }
        out
    }

    pub fn is_segmented(&self) -> bool {
        self.spec.mode.is_segmented()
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
    // The root allocates all partition IDs before any item stage.
    fn child(&self) -> Option<usize> {
        self.ready
            .range(1 + self.tasks[0].reply.len()..)
            .next()
            .copied()
    }
    pub fn next_ready(&self) -> Option<usize> {
        if self.active.len() as u64 >= self.width {
            return None;
        }
        let first = self.ready.first().copied();
        match self.spec.hold {
            Some(h) if first != Some(0) => h.choose_shared(self.held.len() as u64, self.others, self.child(), first),
            _ => first,
        }
    }
    pub fn held(&self) -> u64 {
        self.held.len() as u64
    }
    pub fn finished(&self) -> bool {
        self.completed == self.tasks.len() && self.held.is_empty()
    }
    pub fn release(&mut self, id: usize) -> Result<()> {
        match self.held.get(&id) {
            None => return Err(format!("unexpected release {id}")),
            Some(0) => (),
            Some(_) => return Err(format!("early release {id}: incomplete partition")),
        }
        self.held.remove(&id);
        self.installs.remove(&id);
        Ok(())
    }
    pub fn start(&mut self, id: usize) -> Result<String> {
        if let Some(h) = self.spec.hold {
            if id != 0 && id <= self.tasks[0].reply.len() && self.ready.contains(&id) {
                let held = self.held.len() as u64;
                if held >= h.limit {
                    return Err(format!(
                        "held: partition {id} exceeds lane limit {}",
                        h.limit
                    ));
                }
                if held + self.others >= h.capacity {
                    return Err(format!(
                        "shared: partition {id} exceeds the {} lanes that all statements share",
                        h.capacity
                    ));
                }
                if h.choose_shared(held, self.others, self.child(), Some(id)) != Some(id) {
                    return Err(format!("child priority: partition {id} before ready item"));
                }
            }
        }
        if self.active.len() as u64 >= self.width || !self.ready.remove(&id) {
            return Err(format!("node {id} not ready, repeated or exceeds width"));
        }
        if self.spec.hold.is_some() && id != 0 && self.tasks[id].level == 0 {
            self.held.insert(id, 1);
        }
        self.active.insert(id);
        *self.started.entry(self.tasks[id].resource.clone()).or_insert(0) += 1;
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
        // A rejected completion still belongs in the cancellation snapshot.
        if !self.active.contains(&id) {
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
        let before = self.tasks.len();
        let segmented_listing = id != 0 && t.level == 0 && self.spec.mode.is_segmented();
        if segmented_listing {
            let mut pairs = Vec::with_capacity(names.len());
            for entry in &names {
                let (seg, item) = parse_segment_item(entry)?;
                if !self.seen.insert((p.clone(), item.to_owned())) {
                    return Err("invalid or duplicate identity".into());
                }
                pairs.push((seg.to_owned(), item.to_owned()));
            }
            pairs.sort_unstable();
            names = pairs.iter().map(|(s, it)| format!("{s}:{it}")).collect();
            self.expand_segments(id, &p, &pairs)?;
        } else {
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
        }
        if id != 0 && self.spec.hold.is_some() {
            let owner = 1 + self.tasks[0].reply.binary_search(&p).map_err(|_| "unknown partition")?;
            let remaining = self.held.get_mut(&owner).ok_or("missing lane")?;
            // Replace the listing with all its item and segment stages atomically.
            *remaining = remaining.checked_sub(1).ok_or("lane already complete")? + self.tasks.len() - before;
            if *remaining == 0 {
                self.installs.insert(owner);
            }
        }
        self.tasks[id].reply = names;
        for child in std::mem::take(&mut self.tasks[id].children) {
            self.tasks[child].pending -= 1;
            if self.tasks[child].pending == 0 {
                self.ready.insert(child);
            }
        }
        self.active.remove(&id);
        self.completed += 1;
        Ok(())
    }
}

impl Hold {
    pub fn choose(self, held: u64, child: Option<usize>, waiting: Option<usize>) -> Option<usize> {
        self.choose_shared(held, 0, child, waiting)
    }
    /// As `choose`, while `others` of the `capacity` lanes are held elsewhere.
    pub fn choose_shared(self, held: u64, others: u64, child: Option<usize>, waiting: Option<usize>) -> Option<usize> {
        child.or(if held < self.limit && held.saturating_add(others) < self.capacity { waiting } else { None })
    }
}
