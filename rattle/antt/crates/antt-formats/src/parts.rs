// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A part: what one step of a build carries of a module below it, as clusters of items with their rows.

pub mod index;

use crate::bytes::{Reader, put_str, put_uint};
use crate::envelope::{
    FORMAT, as_the_file_states, content_hash, line_end, seal_of, sealed, sha256,
};
use crate::hash::Digest;
use crate::head::{MadeUnder, Row, Stated, line_of_a_row, stands_for_nothing};
use crate::reads::encode_reads;
use index::{Held, Index};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

/// A part, and the last place in the list of directories at which these very bytes lie.
pub type Met<'b> = (Held<'b>, u32);

/// What stands on a part's `--@ source` line, and for the two hashes on its `--@ exports` line. A part is of no text. And it does
/// not state the hashes of its module's table: they move with every name that comes or goes in the module, and no file of a lower
/// step is held to the table of a module that came as a part. (On the `exports` line a colon follows the word, and a hash of what the part shows, if it shows anything.)
pub const NOTHING: &str = "part";

/// What stands on the `--@ source` line of an interface's part.
pub const OF_AN_INTERFACE: &str = "interface";

/// What the key of a cluster with no item has before its row's name.
pub const ROWS_OF: &str = "rows of ";

/// How a refusal begins where what a check was handed does not fit together.
pub const DISAGREE: &str = "the outputs of the lower steps of the build disagree";

/// One cluster of a part's body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cluster {
    /// the least of its items' names in the kernel; of a cluster of rows alone, "rows of " and the first row's stable name
    pub key: String,
    /// the keys of the clusters of the same module that it mentions, sorted
    pub needs: Vec<String>,
    /// the items of other modules that it mentions
    pub outside: Vec<Beneath>,
    /// what its items rest on, by their names
    pub rests: Vec<(String, Rests)>,
    /// whether it is a definition whose body was left out
    pub left_out: bool,
    /// Of a definition, which enters when it is asked for: the hash of its row, if it has one (`Table::rhash`), by which the row goes while it waits.
    pub by_need: Option<Option<Digest>>,
    /// Of a record, which enters so too: the hashes of its rows. They are written behind the lists.
    pub record: Vec<Digest>,
    /// the items, in antt-text's binary form
    pub items: Vec<u8>,
    /// the rows: a slice of an interface object (`antt_elab::artifact::interface_of`), as JSON text; empty if there are none
    pub rows: Vec<u8>,
}

/// A [`Cluster`] as it lies in a part's bytes.
#[derive(Clone, Copy)]
pub struct Lying<'b> {
    pub all: &'b [u8],
    pub key: &'b str,
    pub left_out: bool,
    pub by_need: Option<Option<Digest>>,
    pub record: bool,
    pub needs: &'b [u8],
    /// [`put_rests`]
    pub lists: &'b [u8],
    pub items: &'b [u8],
    pub rows: &'b [u8],
}

impl<'b> Lying<'b> {
    pub fn read(r: &mut Reader<'b>) -> Result<Lying<'b>, String> {
        let from = r.pos;
        let (key, marks) = (r.str()?, r.uint()?);
        let hash = (marks & 4 != 0).then(|| r.hash().map(Digest)).transpose()?;
        let (needs, lists, items, rows) = (r.bytes()?, r.bytes()?, r.bytes()?, r.bytes()?);
        Ok(Lying {
            all: &r.bytes[from..r.pos],
            key,
            left_out: marks & 1 != 0,
            by_need: (marks & 2 != 0).then_some(hash),
            record: marks & 8 != 0,
            needs,
            lists,
            items,
            rows,
        })
    }

    pub fn needs(&self) -> Result<Vec<&'b str>, String> {
        let (mut r, mut all) = (reading(self.needs), Vec::new());
        while r.pos < r.bytes.len() {
            all.push(r.str()?);
        }
        Ok(all)
    }

    /// How many items it holds.
    pub fn holds(&self) -> Result<u64, String> {
        reading(self.lists).uint()
    }

    pub fn rests(&self, module: &str) -> Result<RestsAndBeneath, String> {
        read_rests(&mut reading(self.lists), module)
    }

    /// The hashes of its rows, if it enters by need.
    pub fn row_hashes(&self) -> Result<Vec<Digest>, String> {
        let mut r = reading(self.lists);
        go_through_rests(&mut r, |_, _| {}, |_, _, _| {})?;
        let behind = self.lists[r.pos..]
            .as_chunks()
            .0
            .iter()
            .map(|it| Digest(*it));
        Ok(self.by_need.flatten().into_iter().chain(behind).collect())
    }

    /// `None`: it has no rows. `refused`: whether the part tells of a refusal.
    pub fn rows(&self, refused: bool) -> Result<Option<Value>, String> {
        if self.rows.is_empty() {
            return Ok(None);
        }
        let rows: Value = (serde_json::from_slice(self.rows))
            .map_err(|e| format!("the rows of {}: {e}", self.key))?;
        let listed = rows["globals"].as_array();
        match refused || !listed.is_some_and(|it| it.iter().any(stands_for_nothing)) {
            true => Ok(Some(rows)),
            false => Err("interface: a row of the part stands for nothing in the kernel".into()),
        }
    }
}

pub fn reading(bytes: &[u8]) -> Reader<'_> {
    Reader { bytes, pos: 0 }
}

/// An item of another module: the module's name, the item's, and [`Rests::whole`] of it. Or, under no module's name, a further sort of a data declaration.
pub type Beneath = (String, String, Digest);

/// What some items of `module` rest on, and what they mention of other modules, sorted. An item's name begins with its module's, which is not written.
pub fn put_rests(out: &mut Vec<u8>, module: &str, rests: &[(String, Rests)], beneath: &[Beneath]) {
    put_uint(out, rests.len() as u64);
    for (name, rests) in rests {
        put_str(out, &name[module.len() + 1..]);
        out.extend_from_slice(&rests.whole.0);
        let more = [rests.stated, rests.body];
        put_uint(out, more.iter().flatten().count() as u64);
        out.extend(more.iter().flatten().flat_map(|it| it.0));
    }
    let modules = || beneath.chunk_by(|a, b| a.0 == b.0);
    put_uint(out, modules().count() as u64);
    for of_one in modules() {
        put_str(out, &of_one[0].0);
        put_uint(out, of_one.len() as u64);
        for (module, name, whole) in of_one {
            put_str(out, &name[module.len()..]);
            out.extend_from_slice(&whole.0);
        }
    }
}

pub type RestsAndBeneath = (Vec<(String, Rests)>, Vec<Beneath>);

pub fn read_rests(r: &mut Reader<'_>, module: &str) -> Result<RestsAndBeneath, String> {
    let (mut rests, mut beneath) = (Vec::new(), Vec::new());
    go_through_rests(
        r,
        |name, it| rests.push(([module, ".", name].concat(), it)),
        |of, name, whole| beneath.push((of.to_string(), [of, name].concat(), whole)),
    )?;
    Ok((rests, beneath))
}

/// What [`put_rests`] wrote, with the names as it wrote them.
pub fn go_through_rests<'b>(
    r: &mut Reader<'b>,
    mut own: impl FnMut(&'b str, Rests),
    mut beneath: impl FnMut(&'b str, &'b str, Digest),
) -> Result<(), String> {
    for _ in 0..r.uint()? {
        let (name, whole) = (r.str()?, Digest(r.hash()?));
        let more = r.uint()?;
        let mut next = |k| (more > k).then(|| r.hash().map(Digest)).transpose();
        let (stated, body) = (next(0)?, next(1)?);
        let it = Rests {
            stated,
            whole,
            body,
        };
        own(name, it);
    }
    for _ in 0..r.uint()? {
        let of = r.str()?;
        for _ in 0..r.uint()? {
            beneath(of, r.str()?, Digest(r.hash()?));
        }
    }
    Ok(())
}

impl Cluster {
    pub fn encoded(&self, module: &str) -> Vec<u8> {
        let (mut out, mut needs, mut lists) = (Vec::new(), Vec::new(), Vec::new());
        put_str(&mut out, &self.key);
        let (by_need, hash) = (self.by_need.is_some(), self.by_need.flatten());
        let record = !self.record.is_empty();
        let marks = [self.left_out, by_need, hash.is_some(), record].map(u64::from);
        put_uint(
            &mut out,
            marks[0] | marks[1] << 1 | marks[2] << 2 | marks[3] << 3,
        );
        out.extend(hash.iter().flat_map(|it| it.0));
        self.needs.iter().for_each(|need| put_str(&mut needs, need));
        put_rests(&mut lists, module, &self.rests, &self.outside);
        lists.extend(self.record.iter().flat_map(|it| it.0));
        for blob in [&needs, &lists, &self.items, &self.rows] {
            put_uint(&mut out, blob.len() as u64);
            out.extend_from_slice(blob);
        }
        out
    }
}

/// The clusters of the part `file`.
pub fn lying_in<'b>(header: &Stated, file: &'b [u8]) -> Result<Vec<Lying<'b>>, String> {
    let mut r = reading(header.kernel_items(file));
    if r.take(4)? != b"APT3" {
        return Err("this part's body does not begin with APT3: the file is damaged".into());
    }
    let n = r.uint()? as usize;
    let mut out = Vec::with_capacity(n.min(1 << 16));
    for _ in 0..n {
        out.push(Lying::read(&mut r)?);
    }
    match r.pos == r.bytes.len() {
        true => Ok(out),
        false => Err("this part has bytes after its last cluster: the file is damaged".into()),
    }
}

/// `clusters`, of one module, each after those that it needs; among those that could come next, the one with the least key. So the
/// order is a function of the set. `Err`: the keys of those that cannot be placed, because they need each other or need one that is
/// not there.
/// `clusters`: each one's key and needs, sorted by the keys, which differ. The answer has their places in that list.
pub fn in_their_order<'k>(clusters: &[(&'k str, Vec<&str>)]) -> Result<Vec<usize>, Vec<&'k str>> {
    let place = |key: &&str| clusters.binary_search_by_key(key, |it| it.0).ok();
    let mut needed_by = vec![Vec::new(); clusters.len()];
    for (at, (_, needs)) in clusters.iter().enumerate() {
        (needs.iter().filter_map(place)).for_each(|j| needed_by[j].push(at));
    }
    let mut waits_for = Vec::from_iter(clusters.iter().map(|it| it.1.len()));
    let ready = (0..clusters.len()).filter(|at| waits_for[*at] == 0);
    let mut ready = std::collections::BinaryHeap::from_iter(ready.map(std::cmp::Reverse));
    let mut out = Vec::with_capacity(clusters.len());
    while let Some(std::cmp::Reverse(next)) = ready.pop() {
        out.push(next);
        for &above in &needed_by[next] {
            waits_for[above] -= 1;
            if waits_for[above] == 0 {
                ready.push(std::cmp::Reverse(above));
            }
        }
    }
    let left = (clusters.iter().zip(waits_for)).filter(|it| it.1 > 0);
    match out.len() == clusters.len() {
        true => Ok(out),
        false => Err(left.map(|it| it.0.0).collect()),
    }
}

/// The clusters of the part `bytes`, whose header is `header`, for a listing: each one's key, and its items in antt-text's
/// binary form.
pub fn listed(header: &Stated, bytes: &[u8]) -> Result<Vec<(String, Vec<u8>)>, String> {
    let clusters = lying_in(header, bytes)?.into_iter();
    Ok((clusters.map(|c| (c.key.to_string(), c.items.to_vec()))).collect())
}

/// Each cluster's key, with a checksum of all its bytes, among which are the hashes of what its items rest on. For a host that plans its runs: no check goes by it.
pub fn sums(header: &Stated, bytes: &[u8]) -> Result<Vec<(String, u64)>, String> {
    let clusters = lying_in(header, bytes)?.into_iter();
    Ok((clusters.map(|c| (c.key.to_string(), index::sum(c.all)))).collect())
}

/// The rows of the part `bytes`, cluster by cluster.
pub fn rows_held(header: &Stated, bytes: &[u8]) -> Result<Vec<Value>, String> {
    let mut all = Vec::new();
    for c in lying_in(header, bytes)? {
        let Some(mut rows) = c.rows(true)? else {
            continue;
        };
        let listed = rows.get_mut("globals").and_then(Value::as_array_mut);
        all.append(listed.ok_or_else(|| format!("the rows of {} are no list", c.key))?);
    }
    Ok(all)
}

/// What an item rests on. `whole`: a hash of its own hashes (a definition's type and body, a declaration's whole content: the hashes to which the cache holds
/// a read) and of the like hash of each item that it mentions. `stated`: the same of the type and of the axioms under the body, for a definition that can enter without it. The names are the kernel's, and the order is theirs, so the hashes are the
/// same in every session that holds the same items under them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rests {
    pub stated: Option<Digest>,
    pub whole: Digest,
    /// Where `whole` ends at the body, and the body is handed on: what `whole` would have been. (Then `stated` is there too.)
    pub body: Option<Digest>,
}

/// What a part states of its module beside the clusters.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Home {
    /// the build that writes it
    pub kernel: String,
    pub name: String,
    pub library: String,
    pub made_under: Vec<MadeUnder>,
    /// the native extensions that it names, and all that it reaches: a body that was left out may rest on them
    pub natives: Vec<String>,
    /// [`Stated::part`]
    pub not_pub: u64,
    /// `antt_elab::session::Own::interface`
    pub interface: bool,
}

/// What a part states of its module's names.
#[derive(Default)]
pub struct Named {
    /// of a module that is shown: the interface object of its `pub` rows, with the names of its `pub` children under [`CHILDREN`], as its line has it
    pub table: Option<String>,
    /// the entries of its `axioms` line, by name
    pub axioms: BTreeMap<String, Value>,
    /// the axioms that its items rest on, each behind its module's name
    pub rests_on: BTreeSet<(String, String)>,
    /// the carried names that were not admitted
    pub refused: BTreeSet<String>,
    /// of the rows that are shown, those that pass on another module's item or a module, and the covered texts ([`Stated::passes`])
    pub passes: BTreeSet<Row>,
}

pub const CHILDREN: &str = "children";

/// The key of a shown part's table that holds [`beside_an_item`], where there are such children. (The rows beside them are under `beside-a-child`.)
pub const BESIDE: &str = "beside";

pub type RowsAndChildren = (Vec<(String, String)>, Vec<String>);

/// Of a part that shows all its module's `pub` names: its rows that denote modules, each a spelling (`X.M` in a block `X`) and a module; and the names of its `pub` children.
pub fn shown_by(part: &Stated) -> Option<RowsAndChildren> {
    let mut table = part.interface_once()?;
    let children = serde_json::from_value(table.get_mut(CHILDREN)?.take()).ok()?;
    let rows: Vec<(String, String, bool)> =
        serde_json::from_value(table.get_mut("modules")?.take()).ok()?;
    let modules = (rows.into_iter()).filter(|row| crate::rows::at_the_blank(&row.1).is_none());
    let modules = modules.map(|row| (row.0.replace(' ', "."), row.1));
    Some((modules.collect(), children))
}

/// The modules whose named blocks its rows denote.
pub fn homes_of_blocks(part: &Stated) -> Vec<String> {
    let table = its_line_has(part, " ")
        .then(|| part.interface_once())
        .flatten();
    let rows = (table.iter()).flat_map(|it| it["modules"].as_array().into_iter().flatten());
    let homes = rows.filter_map(|row| crate::rows::at_the_blank(row[1].as_str()?));
    homes.map(|it| it.0.to_string()).collect()
}

/// Whether these words stand in the part's interface line. (A quote within a string is escaped, so no name holds a key.)
pub fn its_line_has(part: &Stated, words: &str) -> bool {
    let line = part.interface_line.as_deref().unwrap_or_default();
    String::from_utf8_lossy(line).contains(words)
}

/// Of a part that shows names: the module's children that are named like an item of it, each with whether it is `pub`.
pub fn beside_an_item(part: &Stated) -> Vec<(String, bool)> {
    // (hardly any part has the key, and the line is long)
    let may = its_line_has(part, &format!("\"{BESIDE}\":"));
    let listed = || serde_json::from_value(part.interface_once()?.get_mut(BESIDE)?.take()).ok();
    may.then(listed).flatten().unwrap_or_default()
}

/// Of a part that shows names: its module's `pub` children and [`beside_an_item`], each with whether it is `pub`.
pub fn children_listed(part: &Stated) -> BTreeSet<(String, bool)> {
    // (most modules have no child, and the line is long)
    let may = its_line_has(part, &format!("\"{CHILDREN}\":[\""));
    let public = may.then(|| shown_by(part)).flatten().unwrap_or_default().1;
    let public = public.into_iter().map(|name| (name, true));
    public.chain(beside_an_item(part)).collect()
}

/// Whether `content` is the content hash of a part that shows nothing, so that nothing can be named through it.
pub fn shows_nothing(content: &str) -> bool {
    let nothing = encode_reads(&[]);
    as_the_file_states(content) == content_hash(&format!("{NOTHING}:"), &nothing)
}

/// What stands on the `exports` line of a part that shows this table.
pub fn word_for(table: Option<&str>) -> String {
    let shown = table.map(|it| sha256(it.as_bytes()));
    format!("{NOTHING}:{}", shown.unwrap_or_default())
}

/// The lines of a part's head, but for the last two. `imports`: what its `import` lines name, sorted. `word`: [`word_for`] its table.
pub fn head_of(
    home: &Home,
    named: &Named,
    imports: &[String],
    (word, items): (&str, u64),
) -> String {
    let nothing = encode_reads(&[]);
    let mut out = format!(
        "--@ antt-checked {}\n--@ kernel {}\n--@ module {}\n--@ library {}\n--@ source {}\n--@ part {}\n",
        FORMAT,
        home.kernel,
        home.name,
        home.library,
        [NOTHING, OF_AN_INTERFACE][usize::from(home.interface)],
        home.not_pub,
    );
    out += &format!(
        "--@ content {}\n--@ exports {word} {word}\n--@ shows {}\n",
        content_hash(word, &nothing),
        nothing.len()
    );
    for module in imports {
        out += &format!("--@ import {module} - -\n");
    }
    for row in &named.passes {
        // (a named block's own row keeps its mark)
        out += &line_of_a_row(row, row.public || !row.spelling.ends_with('.'));
    }
    out += &format!(
        "--@ reaches\n--@ imports-written {}\n--@ declarations 0\n",
        imports.join(" ")
    );
    for made in &home.made_under {
        out += &made.line();
    }
    out += &format!(
        "--@ natives {}\n--@ walked \n--@ holes []\n--@ axioms {}\n--@ rests-on {}\n",
        home.natives.join(" "),
        json!(named.axioms.values().collect::<Vec<_>>()),
        json!(named.rests_on)
    );
    if !named.refused.is_empty() {
        out += &format!("--@ refused {}\n", json!(named.refused));
    }
    out += "--@ notes []\n";
    out += &format!("--@ reads complete 0 {}\n", nothing.len());
    out + &format!("--@ items {items}\n")
}

/// A part's bytes. `clusters` stand in their order.
pub fn sealed_part(
    home: &Home,
    named: &Named,
    imports: &[String],
    clusters: &[Lying<'_>],
) -> Result<Vec<u8>, String> {
    let nothing = encode_reads(&[]);
    let items = (clusters.iter().map(|c| c.holds())).sum::<Result<u64, String>>()?;
    let (word, table) = (
        word_for(named.table.as_deref()),
        named.table.as_deref().unwrap_or(NO_ROWS),
    );
    let mut body = b"APT3".to_vec();
    put_uint(&mut body, clusters.len() as u64);
    let index = index::index_of(&home.name, (clusters, body.len()), table.as_bytes())?;
    let mut out = head_of(home, named, imports, (&word, items));
    out += &format!("--@ directory {}\n--@ interface {table}\n", index.len());
    body.reserve(clusters.iter().map(|it| it.all.len()).sum::<usize>() + index.len());
    (clusters.iter()).for_each(|it| body.extend_from_slice(it.all));
    (body.extend([&index, &nothing, &nothing].into_iter().flatten()));
    Ok(sealed(&out, &body))
}

/// [`sealed_part`] of clusters that are still to be encoded.
pub fn sealed_of(
    home: &Home,
    named: &Named,
    imports: &[String],
    clusters: &[&Cluster],
) -> Result<Vec<u8>, String> {
    let encoded = Vec::from_iter(clusters.iter().map(|c| c.encoded(&home.name)));
    let lying = encoded.iter().map(|it| Lying::read(&mut reading(it)));
    sealed_part(home, named, imports, &lying.collect::<Result<Vec<_>, _>>()?)
}

/// The interface object of no rows and an empty table, as a line has it.
pub const NO_ROWS: &str = r#"{"derived":[],"exports":[],"globals":[],"modules":[],"uses":[]}"#;

/// Whether the part shows a table with something in it.
pub fn shows_a_table(part: &Stated, bytes: &[u8]) -> bool {
    let some_row = || Index::of(bytes, part).shown().next().is_some();
    !part.tables[0].ends_with(':')
        && (part.interface_line.as_deref() != Some(NO_ROWS.as_bytes()) || some_row())
}

/// The place of the part that is what joining would give. One part alone is that, unless it states that it shows a table, and has nothing in it.
/// (One that has no index gets it by the join.)
pub fn one_has_all(parts: &[Met<'_>], headers: &[&Stated]) -> Result<Option<usize>, String> {
    if headers.iter().any(|it| it.directory == 0) {
        return Ok(None);
    }
    if let ([(alone, _)], [header]) = (parts, headers) {
        let as_sealed = header.tables[0].ends_with(':') || shows_a_table(header, alone.bytes());
        return Ok(as_sealed.then_some(0));
    }
    let (home, named, imports, shown) = heads_joined(parts, headers)?;
    let indexes = Vec::from_iter((parts.iter().zip(headers)).map(|(it, h)| Index::of(it.0, h)));
    let length = |Held(it, afar): Held<'_>| afar.map_or(it.len(), |afar| afar.lengths().0);
    let most = (0..parts.len()).max_by_key(|at| (indexes[*at].clusters(), length(parts[*at].0)));
    let (at, nothing) = (most.ok_or("no part")?, word_for(None));
    let word = shown.map_or(&nothing, |shows| &headers[shows].tables[0]);
    let items = indexes[at].items_before(indexes[at].clusters()) as u64;
    let head = head_of(&home, &named, &imports, (word, items));
    let its = headers[at].head_in(parts[at].0.bytes());
    let (its, head) = (&its[seal_of(its).map_or(0, <[u8]>::len)..], head.as_bytes());
    let rest = its.strip_prefix(&head[line_end(head, 0)..]);
    if rest != Some(format!("--@ directory {}\n", headers[at].directory).as_bytes()) {
        return Ok(None);
    }
    for other in &indexes {
        let Some(unlike) = indexes[at].unlike(other) else {
            return Ok(None);
        };
        for (ours, theirs) in unlike {
            let (ours, theirs) = (indexes[at].cluster(ours)?, other.cluster(theirs)?);
            if !one_item(&home.name, &ours, &theirs)?.left_out || ours.left_out {
                return Ok(None);
            }
        }
    }
    Ok(Some(at))
}

/// THE ONE PLACE where two carried copies of one thing meet that differ. In one snapshot of the sources they are the same bytes, but that one step may have left out a body which
/// another carries. It gives `later` back.
pub fn one_item<'c, 'b>(
    module: &str,
    held: &Lying<'b>,
    later: &'c Lying<'b>,
) -> Result<&'c Lying<'b>, String> {
    let bare = |(name, it): (String, Rests)| (name, it.stated, it.whole);
    let [a, b] = [held, later].map(|it| it.rests(module));
    let alike = (a?.0.into_iter().map(bare)).eq(b?.0.into_iter().map(bare));
    match alike && (later.left_out || held.left_out) {
        true => Ok(later),
        false => Err(format!(
            "{DISAGREE}: two of them carry different copies of {}. They were not made from one state of the sources, or one step had as a text what another has as an interface: then check it over that interface",
            later.key
        )),
    }
}

/// What the head of `joined` is made of, but for the table: the place of a part that shows it.
#[allow(clippy::type_complexity)]
pub fn heads_joined(
    parts: &[Met<'_>],
    headers: &[&Stated],
) -> Result<(Home, Named, Vec<String>, Option<usize>), String> {
    let (first, mut named) = (headers.first().ok_or("no part")?, Named::default());
    let mut home = Home {
        kernel: first.kernel.clone(),
        name: first.module.clone(),
        library: first.library.clone(),
        made_under: first.made_under.clone(),
        natives: first.natives.clone().unwrap_or_default(),
        not_pub: first.part.unwrap_or_default(),
        interface: first.source == OF_AN_INTERFACE,
    };
    let (mut imports, mut shown) = (BTreeSet::new(), None::<usize>);
    for (at, header) in headers.iter().enumerate() {
        if home.name != header.module {
            return Err(format!(
                "parts of two modules, {} and {}",
                home.name, header.module
            ));
        }
        if first.source != header.source {
            return Err("one copy is an interface's, and another is not".into());
        }
        if at > 0 {
            (home.natives).extend(header.natives.iter().flatten().cloned());
            home.natives.sort();
            home.natives.dedup();
        }
        imports.extend(header.imports.iter().map(|line| line.module.clone()));
        if shows_a_table(header, parts[at].0.bytes())
            && headers[*shown.get_or_insert(at)].tables[0] != header.tables[0]
        {
            return Err(format!(
                "{DISAGREE}: two of them show different names of the module. They were not made from one state of the sources"
            ));
        }
        named.refused.extend(header.refused.iter().cloned());
        named.passes.extend(header.passes.iter().cloned());
        let below = header.rests_on.iter().flatten();
        (named.rests_on).extend(below.map(|it| (it.module.clone(), it.name.clone())));
    }
    let mut by_last = Vec::from_iter(parts.iter().map(|it| it.1).zip(headers));
    by_last.sort_by_key(|it| it.0);
    for (_, header) in by_last {
        if header.made_under.iter().all(|it| it.bytes_alone) {
            home.made_under = header.made_under.clone();
        }
        let axioms = header.axioms.iter().filter_map(|line| line.0.as_array());
        for axiom in axioms.flatten() {
            let name = axiom["name"].as_str().unwrap_or_default();
            named.axioms.insert(name.to_string(), axiom.clone());
        }
    }
    Ok((home, named, imports.into_iter().collect(), shown))
}

/// Several parts of one module as one: the first's head (but the limits of a part that says `alone`, so that the mark is carried on), the imports of all, and the clusters of all, each once, in the order of
/// [`in_their_order`]. `Err`: one of them is damaged, or they are of different modules, or they disagree.
/// Of the limits that say `alone` and of an axiom's entry the last counts, by the place at which each part was last met. So this is what joining every copy in the list's order gives.
pub fn joined(parts: &[Met<'_>], headers: &[&Stated]) -> Result<Vec<u8>, String> {
    let (home, mut named, imports, shown) = heads_joined(parts, headers)?;
    let mut clusters: BTreeMap<&str, Lying<'_>> = BTreeMap::new();
    for (bytes, header) in parts.iter().map(|it| it.0.bytes()).zip(headers) {
        header.intact(bytes)?;
        for cluster in lying_in(header, bytes)? {
            let held = clusters.entry(cluster.key).or_insert(cluster);
            if held.all != cluster.all && !one_item(&home.name, held, &cluster)?.left_out {
                *held = cluster;
            }
        }
    }
    let table = shown.map(|at| headers[at].interface_in(parts[at].0.bytes()));
    named.table = table.map(|it| String::from_utf8_lossy(it).into());
    let all = Vec::from_iter(clusters.into_values());
    let needs = all.iter().map(|c| Ok((c.key, c.needs()?)));
    let order = in_their_order(&needs.collect::<Result<Vec<_>, String>>()?).map_err(|keys| {
        format!(
            "the clusters {} cannot be put in order: they need each other, or a cluster that no part holds",
            keys.join(", ")
        )
    })?;
    let clusters = Vec::from_iter(order.into_iter().map(|at| all[at]));
    sealed_part(&home, &named, &imports, &clusters)
}

/// Whether the part's table leads to other modules' tables.
pub fn shows_a_module(part: &Stated) -> bool {
    !its_line_has(part, "\"modules\":[]")
}
