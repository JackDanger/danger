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

fn replay(m: &mut Machine, block: &TraceBlock<'_>, held: bool) -> Result<()> {
    let mut acquired = None;
    let mut lines_seen = 0usize;
    for (offset, line) in block.body.lines().enumerate() {
        lines_seen = offset + 1;
        let line_no = block.start_line + offset;
        let loc = |e: String| format!("{}:{line_no}: statement {}: {e}", block.file, block.sid);
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        if fields.first() != Some(&block.sid) {
            return Err(loc(format!("wrong statement: {line}")));
        }
        let raw = fields.get(2).ok_or_else(|| loc("missing node id".into()))?;
        let id = raw.parse::<usize>().map_err(|_| loc("invalid id".into()))?;
        if &id.to_string() != raw {
            return Err(loc("noncanonical id".into()));
        }
        if let Some(partition) = acquired {
            if id != partition || fields[1] != "start" {
                return Err(loc(format!("acquire {partition} must immediately precede start {partition}")));
            }
        }
        let partition = held && id != 0 && id <= m.tasks[0].reply.len();
        match fields[..] {
            [_, "acquire", _] => {
                if !partition {
                    return Err(loc(format!("unexpected acquire {id}")));
                }
                acquired = Some(id);
            }
            [_, "start", _, resource, partition_name, inputs] => {
                if partition && acquired.take().is_none() {
                    return Err(loc(format!("missing acquire {id}")));
                }
                let request = m.start(id).map_err(loc)?;
                if request != format!("{id} {resource} {partition_name} {inputs}") {
                    return Err(loc(format!("wrong resource or identity: expected {request}")));
                }
            }
            [_, "done", _, reply] => m.complete(id, reply).map_err(loc)?,
            // Completion queues an install only after the last dependency.
            [_, "installed", _] => {
                if !m.installs.remove(&id) {
                    return Err(loc(format!("unexpected installed {id}")));
                }
            }
            [_, "release", _] if m.installs.contains(&id) => {
                return Err(loc(format!("early release {id}: missing installed {id}")));
            }
            [_, "release", _] => m.release(id).map_err(loc)?,
            _ => return Err(loc(format!("invalid event: {line}"))),
        }
    }
    if acquired.is_some() || !m.finished() {
        let end_line = block.start_line + lines_seen;
        return Err(format!("{}:{end_line}: statement {}: incomplete statement", block.file, block.sid));
    }
    Ok(())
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
    let (mode, size, unit) = match spec.mode {
        Mode::Items => ("items", 1, "n"),
        Mode::Fold => ("fold", 0, "p"),
        Mode::ItemPages(k, _) => ("item_pages", k, "pages"),
        Mode::Pages(k) => ("pages", k, "pages"),
        Mode::Segments => ("segments", 0, "segments"),
        Mode::ItemSegments(_) => ("item_segments", 0, "segments"),
        Mode::Packed(k) => ("packed", k, "groups"),
    };
    let p = m.tasks[0].reply.len();
    let (mut n, mut units, mut levels) = (0, 0, 0);
    // Count directly from listings, independently of the concrete task graph.
    for listing in &m.tasks[1..1 + p] {
        let mut count = listing.reply.len();
        n += count;
        if mode == "packed" {
            let mut depth = 0;
            while count > 1 {
                units += count / size + usize::from(count % size > 1);
                count = count.div_ceil(size);
                depth += 1;
            }
            levels = levels.max(depth);
        } else if mode == "fold" {
            units += 1;
        } else if matches!(spec.mode, Mode::Segments | Mode::ItemSegments(_)) {
            let segs: BTreeSet<&str> = listing
                .reply
                .iter()
                .filter_map(|e| e.split_once(':').map(|(s, _)| s))
                .collect();
            units += segs.len();
        } else {
            units += count.div_ceil(size);
        }
    }
    for (k, v) in [("p", p), ("n", n)] {
        dag.env.insert(k.into(), v as u64);
    }
    dag.env.insert(unit.into(), units as u64);
    if mode == "packed" {
        dag.env.insert("levels".into(), levels);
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
