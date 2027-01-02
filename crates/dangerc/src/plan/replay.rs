use super::dag::{Dag, Node};
use super::runtime::{valid, Listing, Machine, Mode, Result};
use super::{q, strings};
use std::collections::BTreeSet;
use std::fmt::Write;

pub(super) struct TraceBlock<'a> {
    pub file: &'a str,
    pub sid: &'a str,
    pub body: &'a str,
    /// 1-based line number in `file` of the first line of `body`.
    pub start_line: usize,
}

pub(super) fn statements<'a>(
    key: &str,
    file: &'a str,
    text: &'a str,
    expected: Option<&str>,
) -> Result<Vec<TraceBlock<'a>>> {
    let mut seen = BTreeSet::new();
    let mut result = vec![];
    let mut rest = text;
    let mut line_no = 1usize;
    while !rest.is_empty() {
        let header_line = line_no;
        let (header, body) = rest
            .split_once('\n')
            .ok_or_else(|| format!("{file}:{header_line}: missing statement body"))?;
        line_no += 1;
        let fields: Vec<_> = header.split_ascii_whitespace().collect();
        let ["begin", value, sid] = fields[..] else {
            return Err(format!("{file}:{header_line}: expected begin VALUE STATEMENT"));
        };
        if value != key || !valid(sid) || expected.is_some_and(|s| s != sid) || !seen.insert(sid) {
            return Err(format!("{file}:{header_line}: wrong value, invalid or repeated statement"));
        }
        let body_start_line = line_no;
        rest = body;
        loop {
            if rest.is_empty() {
                return Err(format!("{file}:{header_line}: missing end statement"));
            }
            let (line, tail) = rest.split_once('\n').unwrap_or((rest, ""));
            if line.split_ascii_whitespace().eq(["end", sid]) {
                result.push(TraceBlock {
                    file,
                    sid,
                    body: &body[..body.len() - rest.len()],
                    start_line: body_start_line,
                });
                line_no += 1;
                rest = tail;
                break;
            }
            line_no += 1;
            rest = tail;
        }
    }
    if result.is_empty() {
        return Err(format!("{file}:1: no statements"));
    }
    Ok(result)
}

/// One statement's progress through its own lines of a trace.
#[derive(Default)]
struct Cursor {
    acquired: Option<usize>,
}

impl Cursor {
    /// Check and apply one event line of statement `sid`.
    fn event(&mut self, m: &mut Machine, sid: &str, held: bool, line: &str) -> Result<()> {
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        if fields.first() != Some(&sid) {
            return Err(format!("wrong statement: {line}"));
        }
        let raw = fields.get(2).ok_or("missing node id")?;
        let id = raw.parse::<usize>().map_err(|_| "invalid id")?;
        if &id.to_string() != raw {
            return Err("noncanonical id".into());
        }
        if let Some(partition) = self.acquired {
            if id != partition || fields[1] != "start" {
                return Err(format!("acquire {partition} must immediately precede start {partition}"));
            }
        }
        let partition = held && id != 0 && id <= m.tasks[0].reply.len();
        match fields[..] {
            [_, "acquire", _] => {
                if !partition {
                    return Err(format!("unexpected acquire {id}"));
                }
                self.acquired = Some(id);
            }
            [_, "start", _, resource, partition_name, inputs] => {
                if partition && self.acquired.take().is_none() {
                    return Err(format!("missing acquire {id}"));
                }
                let request = m.start(id)?;
                if request != format!("{id} {resource} {partition_name} {inputs}") {
                    return Err(format!("wrong resource or identity: expected {request}"));
                }
            }
            [_, "done", _, reply] => m.complete(id, reply)?,
            // Completion queues an install only after the last dependency.
            [_, "installed", _] => {
                if !m.installs.remove(&id) {
                    return Err(format!("unexpected installed {id}"));
                }
            }
            [_, "release", _] if m.installs.contains(&id) => {
                return Err(format!("early release {id}: missing installed {id}"));
            }
            [_, "release", _] => m.release(id)?,
            _ => return Err(format!("invalid event: {line}")),
        }
        Ok(())
    }
    fn finished(&self, m: &Machine) -> bool {
        self.acquired.is_none() && m.finished()
    }
}

fn replay(m: &mut Machine, block: &TraceBlock<'_>, held: bool) -> Result<()> {
    let mut cursor = Cursor::default();
    let mut lines_seen = 0usize;
    for (offset, line) in block.body.lines().enumerate() {
        lines_seen = offset + 1;
        let line_no = block.start_line + offset;
        cursor
            .event(m, block.sid, held, line)
            .map_err(|e| format!("{}:{line_no}: statement {}: {e}", block.file, block.sid))?;
    }
    if !cursor.finished(m) {
        let end_line = block.start_line + lines_seen;
        return Err(format!("{}:{end_line}: statement {}: incomplete statement", block.file, block.sid));
    }
    Ok(())
}

/// Who may appear in a trace of statements that share one set of lanes.
pub(super) enum Holder {
    /// A held listing value: its plan and width.
    Plan(Listing, u64, u64),
    /// Code outside a plan: at most `lanes` held at once, `blocked` pool threads each.
    User(u64, u64),
}

enum Open {
    Plan(Box<Machine>, Cursor, bool, u64),
    User(u64, u64, u64),
}

impl Open {
    fn held(&self) -> u64 {
        match self {
            Open::Plan(m, ..) => m.held(),
            Open::User(_, held, _) => *held,
        }
    }
    fn blocked(&self) -> u64 {
        match self {
            Open::Plan(_, _, _, b) | Open::User(_, _, b) => *b,
        }
    }
}

/// Replay the interleaved statements of `text` together: each against its own plan, as
/// `--trace` does, and all of them against the `capacity` lanes they share. Returns the
/// `trace` object of the share report, and each `ensures` that a statement returned without.
pub(super) fn shared(
    holders: &std::collections::BTreeMap<String, Holder>,
    capacity: u64,
    ensures: &std::collections::BTreeMap<String, super::parse::Ensures>,
    args: &std::collections::BTreeMap<String, super::arithmetic::Env>,
    file: &str,
    text: &str,
) -> Result<(String, Vec<String>)> {
    for (name, e) in ensures {
        for v in [&e.value, &e.runs] {
            if !holders.contains_key(v) {
                return Err(format!("ensures {name}: `{v}` is not a held plan value or a user of the shared lanes"));
            }
        }
        if !e.unless.is_empty() && matches!(holders.get(&e.value), Some(Holder::User(..))) {
            return Err(format!("ensures {name}: `{}` is a user of the shared lanes, which has no parameters for an `unless` to read", e.value));
        }
    }
    let mut open: std::collections::BTreeMap<&str, Open> = std::collections::BTreeMap::new();
    // Each open statement: its value, when it began, and the `ensures` it still owes.
    let mut began: std::collections::BTreeMap<&str, (&str, usize, BTreeSet<&str>)> = std::collections::BTreeMap::new();
    let mut broken = Vec::new();
    // For each `ensures`: the statements that returned, and those that kept it.
    let mut counts: std::collections::BTreeMap<&str, (usize, usize, usize)> = ensures.keys().map(|k| (k.as_str(), (0, 0, 0))).collect();
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    let mut statements = Vec::new();
    let (mut max_held, mut max_blocked, mut max_open) = (0u64, 0u128, 0usize);
    for (offset, line) in text.lines().enumerate() {
        let line_no = offset + 1;
        let at = |e: String| format!("{file}:{line_no}: {e}");
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        match fields[..] {
            ["begin", value, sid] => {
                let holder = holders.get(value).ok_or_else(|| at(format!("`{value}` is not a held plan value or a user of the shared lanes")))?;
                if !valid(sid) || !seen.insert(sid) {
                    return Err(at(format!("invalid or repeated statement {sid}")));
                }
                statements.push(format!(r#"{{"statement":{},"value":{}}}"#, q(sid), q(value)));
                let owed = ensures.iter().filter(|(_, e)| e.value == value).map(|(k, _)| k.as_str()).collect();
                began.insert(sid, (value, line_no, owed));
                open.insert(
                    sid,
                    match holder {
                        Holder::Plan(spec, width, blocked) => Open::Plan(Box::new(Machine::new(spec.clone(), *width)), Cursor::default(), spec.hold.is_some(), *blocked),
                        Holder::User(lanes, blocked) => Open::User(*lanes, 0, *blocked),
                    },
                );
                max_open = max_open.max(open.len());
            }
            ["end", sid] => {
                // The plan's parameters at its return, with its arguments: what an `unless` reads.
                let mut env = super::arithmetic::Env::new();
                let done = match open.remove(sid) {
                    Some(Open::Plan(m, cursor, ..)) => {
                        env.extend(m.parameters().into_iter().map(|(k, v)| (k.to_owned(), v)));
                        cursor.finished(&m)
                    }
                    Some(Open::User(_, held, _)) => held == 0,
                    None => return Err(at(format!("end of statement {sid}, which is not open"))),
                };
                if !done {
                    return Err(at(format!("statement {sid}: incomplete statement")));
                }
                let (value, start, owed) = began.remove(sid).expect("an open statement began");
                // A statement of OTHER that began after one of VALUE and ends before it is what that one owed.
                for name in ensures.iter().filter(|(_, e)| e.runs == value).map(|(k, _)| k) {
                    for owes in began.values_mut().filter(|(_, since, _)| *since < start).map(|(_, _, o)| o) {
                        owes.remove(name.as_str());
                    }
                }
                if let Some(given) = args.get(value) {
                    env.extend(given.iter().map(|(k, v)| (k.clone(), *v)));
                }
                for name in ensures.iter().filter(|(_, e)| e.value == value).map(|(k, _)| k.as_str()) {
                    let count = counts.get_mut(name).expect("counted");
                    count.0 += 1;
                    let mut excused = false;
                    for c in &ensures[name].unless {
                        excused |= c.holds(&env).map_err(|e| at(format!("ensures {name}: `unless {{ {} }}`: {e}", c.text())))?;
                    }
                    if excused {
                        count.2 += 1;
                    } else if owed.contains(name) {
                        broken.push(format!("{file}:{line_no}: ensures {name}: statement {sid} of {value} returns, and no statement of {} began and ended inside it", ensures[name].runs));
                    } else {
                        count.1 += 1;
                    }
                }
            }
            [sid, ..] => {
                let total: u64 = open.values().map(Open::held).sum();
                let entry = open.get_mut(sid).ok_or_else(|| at(format!("event of statement {sid}, which is not open")))?;
                let others = total - entry.held();
                let loc = |e: String| at(format!("statement {sid}: {e}"));
                match entry {
                    Open::Plan(m, cursor, held, _) => {
                        m.others = others;
                        cursor.event(m, sid, *held, line).map_err(loc)?;
                    }
                    Open::User(lanes, held, _) => match fields[1..] {
                        ["acquire"] if *held >= *lanes => return Err(loc(format!("holds more than its {lanes} lanes"))),
                        ["acquire"] if *held + others >= capacity => {
                            return Err(loc(format!("shared: exceeds the {capacity} lanes that all statements share")))
                        }
                        ["acquire"] => *held += 1,
                        ["release"] if *held == 0 => return Err(loc("release without a lane".into())),
                        ["release"] => *held -= 1,
                        _ => return Err(loc(format!("invalid event: {line}"))),
                    },
                }
                max_held = max_held.max(open.values().map(Open::held).sum());
                max_blocked = max_blocked.max(open.values().map(|o| u128::from(o.held()) * u128::from(o.blocked())).sum());
            }
            [] => return Err(at("empty line".into())),
        }
    }
    if let Some(sid) = open.keys().next() {
        return Err(format!("{file}: statement {sid}: missing end statement"));
    }
    if statements.is_empty() {
        return Err(format!("{file}:1: no statements"));
    }
    let kept: Vec<String> = counts
        .iter()
        .map(|(name, (returned, kept, excused))| format!(r#"{{"name":{},"value":{},"runs":{},"returned":{returned},"kept":{kept},"excused":{excused}}}"#, q(name), q(&ensures[*name].value), q(&ensures[*name].runs)))
        .collect();
    Ok((
        format!(
            r#"{{"statements":[{}],"concurrent":{max_open},"max_held":{max_held},"max_blocked":{max_blocked},"ensures":[{}]}}"#,
            statements.join(","),
            kept.join(",")
        ),
        broken,
    ))
}

// Exercise gates and the actual async underfill check, without weakening the
// claim for tiny external listings with no parallel work.
fn sample(m: &mut Machine, serial: bool) -> Result<()> {
    let segmented = m.is_segmented();
    while !m.finished() {
        while let Some(id) = m.next_ready() {
            m.start(id)?;
            if serial {
                break;
            }
        }
        let id = *m.active.first().ok_or("stuck plan")?;
        let t = &m.tasks[id];
        let reply = match (id, t.level, t.produces) {
            (0, _, _) => "p,q,r".into(),
            (1, _, _) if segmented => "s1:a,s1:b,s2:c,s3:d,s3:e".into(),
            (1, _, _) => "a,b,c,d,e".into(),
            (2, _, _) if segmented => "s1:a".into(),
            (2, _, _) => "a".into(),
            (_, _, true) => format!("out{id}"),
            _ => "-".into(),
        };
        m.complete(id, &reply)?;
        while let Some(&partition) = m.installs.first() {
            m.release(partition)?;
        }
    }
    Ok(())
}

pub(super) fn expand<'a>(
    spec: &Listing,
    dag: &mut Dag<'a>,
    trace: Option<&TraceBlock<'_>>,
    plant: bool,
) -> Result<(Machine, String, Option<String>)> {
    let mut m = Machine::new(spec.clone(), dag.width);
    if let Some(block) = trace {
        replay(&mut m, block, spec.hold.is_some())?;
    } else {
        sample(&mut m, false)?;
    }
    let serial = if plant {
        match sample(&mut Machine::new(spec.clone(), dag.width), true) {
            Err(e) if e.starts_with("active:") => Some(e),
            Err(e) => return Err(e),
            Ok(()) => None,
        }
    } else {
        None
    };
    let mode = match spec.mode {
        Mode::Items => "items",
        Mode::Fold => "fold",
        Mode::ItemPages(..) => "item_pages",
        Mode::Pages(_) => "pages",
        Mode::Segments => "segments",
        Mode::ItemSegments(_) => "item_segments",
        Mode::Packed(_) => "packed",
    };
    let size = match spec.mode {
        Mode::Items => 1,
        Mode::ItemPages(k, _) | Mode::Pages(k) | Mode::Packed(k) => k,
        _ => 0,
    };
    // Counted from the listings, apart from the task graph, by the runtime's own count.
    for (k, v) in m.parameters() {
        dag.env.insert(k.into(), v);
    }
    for r in [&spec.root, &spec.partition]
        .into_iter()
        .chain(&spec.stages)
    {
        dag.work.insert(r.clone(), 0);
    }
    let survivors = m
        .survivors()
        .map(|(p, s)| format!("{}:{}", q(p), q(s)))
        .collect::<Vec<_>>()
        .join(",");
    let split = match spec.mode {
        Mode::ItemPages(_, n) | Mode::ItemSegments(n) => format!(r#","item_stages":{n}"#),
        _ => String::new(),
    };
    let hold = spec.hold.map_or_else(String::new, |h| format!(
        r#","hold":{{"resource":"lane","until":"install","limit":{},"capacity":{},"blocked":{},"pool":{}}}"#,
        h.limit, h.capacity, h.blocked, h.pool
    ));
    let extra = format!(
        r#""statement":{},"contract":{{"schema":"danger.listing.v1","root":{},"partition":{},"mode":"{mode}","size":{size}{split},"stages":[{}]{hold}}},"survivors":{{{survivors}}},"#,
        trace.map_or("null".into(), |b| q(b.sid)),
        q(&spec.root),
        q(&spec.partition),
        strings(spec.stages.iter())
    );
    Ok((m, extra, serial))
}

pub(super) fn graph<'a>(m: &'a Machine, dag: &mut Dag<'a>) -> String {
    let mut nodes = String::new();
    for (id, t) in m.tasks.iter().enumerate() {
        *dag.work.get_mut(&t.resource).unwrap() += 1;
        dag.nodes.push(Node {
            family: &t.resource,
            index: id,
            resource: &t.resource,
            after: t.after.clone(),
        });
        if id != 0 {
            nodes.push(',');
        }
        write!(nodes,r#"{{"id":{id},"resource":{},"partition":{},"inputs":{:?},"level":{},"after":{:?},"reply":[{}]}}"#,q(&t.resource),q(&t.partition),m.inputs(id),t.level,t.after,strings(t.reply.iter())).unwrap();
    }
    nodes
}

#[cfg(test)]
mod tests {
    use super::super::runtime::{Hold, Listing, Machine, Mode};

    #[test]
    fn a_partition_waits_for_a_lane_that_another_statement_holds() {
        let spec = Listing {
            root: "keeper.partitions".into(),
            partition: "keeper.parts".into(),
            stages: vec!["s3.list".into()],
            mode: Mode::Items,
            hold: Some(Hold { limit: 2, capacity: 3, blocked: 1, pool: 3 }),
        };
        let mut m = Machine::new(spec, 2);
        assert_eq!(m.start(0).unwrap(), "0 keeper.partitions - -");
        m.complete(0, "p,q").unwrap();
        m.others = 3;
        assert_eq!(m.next_ready(), None);
        assert!(m.start(1).unwrap_err().starts_with("shared: partition 1 exceeds the 3 lanes"));
        m.others = 2;
        assert_eq!(m.next_ready(), Some(1));
        m.start(1).unwrap();
        assert_eq!((m.held(), m.next_ready()), (1, None));
        m.others = 0;
        assert_eq!(m.next_ready(), Some(2));
    }
}
