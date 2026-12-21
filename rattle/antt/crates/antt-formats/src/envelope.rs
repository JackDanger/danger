// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checked file from outside: lines that begin `--@ `, a body, and the sums that seal them.

use crate::checksum::Xxh64;

/// The format's version: bumped whenever the layout or the meaning of a loaded item
/// changes. Part of the `kernel` line. (Not for a new key in the reports of the holes line, a new word of an `asked` line, or the word `alone` in a limits line: antt alone reads those, and
/// the `kernel` line holds the build too, so no build reads another's.)
/// (37 named two layouts, one after the other. So did 41, within one afternoon. 42: a row of the interface says whether it is an axiom, `"axiom"`. 43: a note of the notes line has its kind. 44: the `--@ warnings` line. 45: the directory behind the items, and its `--@ directory` line. 47: an item of the `--@ warnings` line may have two more entries. 52: the `--@ rests-on` line and the reads that hold it. 53: a module that was not admitted whole has a file, with rows that stand for nothing in the kernel and the `--@ skipped` and `--@ refused` lines. 56: compiled functions are the new compiler of matches'. 62: a word of the `--@ imports-written` line may be a path and a module. 63: a definition's type is written ahead of its body, and the directory says what a definition needs by its statement. 64: the directory lists other modules' types too. 65: a part states what each item rests on, and may leave a body out. 68: a row says whether it is marked `pattern`. 69: so does what a table says of a name. 72: a word of the `--@ imports-written` line may be a path and what it meant among mounts. 73: a derived entry lists `Below.0`. 74: a word of the `--@ imports-written` line may be a child and the library mounted there. 76: or a module that could not be had. 78: a name has `◌` for a hole and no marks of an escape. 80: a `passes` line says whether its row denotes an item or a module. 81: a node's record may be marked as its item's own, and records stand in the order of a walk. 82: a sort's derived entry names `set_by_fields`, `"isSet"`. 83: the interface has no `members`. 84: a derived entry names `discrete_by_fields`, `"discrete"`. 85: a position of a `telescope` may be an instance's, and a row says whether it is marked `instance`. 86: a segment of a name that antt made begins with `@`, and the key `Below.0` is `belows`. 87: the `asked`, `not-had`, `applies` and `covers` lines, and the paths behind a `written` line's `-`. 88: the `tactics` line. 90: `..` under `at` and `taken-at`. 91: `"args:N"` in `determined` is a set of later positions, a bit for each, and a constructor's row has it too. 95: `blocks`, the named blocks of a module. The numbers are given out once each, and a landing never leaves the number at or below what it was.)
pub const FORMAT: u32 = 98;

/// The first line of a cache entry that says "this module is elaborated from source" (no
/// artifact could be written for it at this source hash): `--@ antt-source-only <FORMAT>`, then the kernel
/// and source lines as in an artifact.
pub const SOURCE_ONLY_MARK: &str = "--@ antt-source-only";

/// Which key of `Header::json`'s object gives what each kind of header line states: the line's word behind `--@ `, and the key. Every kind of line that
/// `Header::parse` reads is here, so a reader who holds two objects to one another misses no line. `docs/tooling.md` has the table, and
/// `crates/antt/tests/cli_print_json.rs` holds the files that antt writes, the table and the page to one another.
/// Its order is the order of the lines in a file ([`crate::head::Stated::lines`]).
pub const LINE_KEYS: [(&str, &str); 47] = [
    ("antt-checked", "format"),
    ("seal", "seal"),
    ("antt-source-only", "format"),
    ("kernel", "kernel"),
    ("module", "module"),
    ("library", "library"),
    ("source", "source"),
    ("why", "why"),
    ("part", "part"),
    ("content", "content"),
    ("exports", "tables"),
    ("shows", "sections"),
    ("import", "imports"),
    ("saw", "saw"),
    ("stands", "stands"),
    ("written", "written"),
    ("passes", "passes"),
    ("applies", "applies"),
    ("covers", "covers"),
    ("reaches", "reaches"),
    ("unowned", "unowned"),
    ("over-parts", "over_parts"),
    ("imports-written", "imports_written"),
    ("not-had", "not_had"),
    ("asked", "asked"),
    ("declarations", "declarations"),
    ("limits", "made_under"),
    ("natives", "natives"),
    ("walked", "walked"),
    ("paths", "paths"),
    ("unused", "unused_use"),
    ("warnings", "header_warnings"),
    ("tactics", "tactic_calls"),
    ("handles", "handles"),
    ("holes", "holes"),
    ("axioms", "axioms"),
    ("rests-on", "rests_on"),
    ("skipped", "skipped_declarations"),
    ("refused", "refused_declarations"),
    ("notes", "notes"),
    ("reads", "reads"),
    ("items", "items"),
    ("directory", "sections"),
    ("head", "head"),
    ("interface", "interface"),
    ("digest", "digest"),
    ("body", "sections"),
];

/// The format's number that a cached file states on its first line, a checked file's or a source-only mark's, whichever build and format wrote it. `None`: it is
/// neither, or states no such number. For whoever is refused a file (`Header::parse`) and wants to tell a file of another format from a damaged one without reading the refusal's words.
pub fn stated_format(bytes: &[u8]) -> Option<u32> {
    let line = bytes.split(|&b| b == b'\n').next()?;
    let stated = (line.strip_prefix(b"--@ antt-checked ")).or_else(|| {
        line.strip_prefix(SOURCE_ONLY_MARK.as_bytes())?
            .strip_prefix(b" ")
    })?;
    std::str::from_utf8(stated).ok()?.trim().parse().ok()
}

/// sha256 of some bytes, as `sha256:<hex>`.
pub fn sha256(bytes: &[u8]) -> String {
    let mut h = crate::hash::Sha256::new();
    h.bytes(bytes);
    format!("sha256:{}", h.finish().to_hex())
}

/// A module's CONTENT hash: of all that a reader of the module can see of it, and of nothing else. That is what it
/// shows of its rows and items (`shows`: the list of `shows` as the file holds it, `encode_reads`) and its whole
/// table's hash (`whole_table`: `shallow_exports_hash`), which settles the `pub` view's too. It seals the list in the
/// file, and tells a run whether a module shows what it showed before. (Until format 35 its readers' `--@ import` and
/// `--@ saw` lines recorded it.) It does not move when the file is written again with
/// other lines about other modules or other limits, nor for a comment or a position.
pub fn content_hash(whole_table: &str, shows: &[u8]) -> String {
    let mut h = crate::hash::Sha256::new();
    h.bytes(b"antt-content-2");
    h.bytes(whole_table.as_bytes());
    h.bytes(shows);
    format!("sha256:{}", h.finish().to_hex())
}

/// [`crate::head::Stated::content`] without a part's seal.
pub fn as_the_file_states(content: &str) -> &str {
    content.split_once('+').map_or(content, |it| it.0)
}

/// How many bytes at the end of a file's body region its two lists take, read off its header lines one at a time: what
/// the module shows (`--@ shows`), then its reads (`--@ reads complete`). A line of another kind, or one that states no
/// number, changes nothing.
#[derive(Clone, Copy, Default)]
pub struct Lists {
    pub shows: usize,
    pub reads: usize,
}

impl Lists {
    pub fn note(&mut self, line: &[u8]) {
        let number = |word: Option<&[u8]>| std::str::from_utf8(word?).ok()?.trim().parse().ok();
        if let Some(stated) = line.strip_prefix(b"--@ shows ") {
            self.shows = number(Some(stated)).unwrap_or(self.shows);
        } else if let Some(stated) = line.strip_prefix(b"--@ reads complete ") {
            self.reads = number(stated.split(|&b| b == b' ').nth(1)).unwrap_or(self.reads);
        }
    }

    /// The parts of the body region `body` that the `--@ digest` line covers: what stands before the list of what the
    /// module shows, and what stands after it. (All of it, if the lines claim more than there is.)
    pub fn around_what_is_shown(self, body: &[u8]) -> [&[u8]; 2] {
        let end = body.len().checked_sub(self.reads);
        match end.and_then(|end| Some((end.checked_sub(self.shows)?, end))) {
            Some((from, end)) => [&body[..from], &body[end..]],
            None => [body, &[]],
        }
    }
}

/// Where the line of `bytes` that begins at `pos` ends: behind its newline, or where `bytes` ends if it has none.
pub fn line_end(bytes: &[u8], pos: usize) -> usize {
    // (An interface line is long. Each block is gone through to its end, with no way out in the middle, so that the compiler compares many bytes at once.)
    let without = (bytes[pos..].as_chunks::<64>().0.iter())
        .take_while(|block| !block.iter().fold(false, |found, &b| found | (b == b'\n')))
        .count();
    let from = pos + 64 * without;
    let newline = bytes[from..].iter().position(|&b| b == b'\n');
    newline.map_or(bytes.len(), |at| from + at + 1)
}

/// The digest an artifact's `--@ digest` line carries: the checksum (`crate::checksum`) of the file with that one
/// header line left out (the `--@ digest …` line among the leading `--@ ` lines — `Header::parse`
/// admits only one; the header ends at the `--@ body` line), and, since format 26, without the list of what the module
/// shows. That list is under the content hash ([`content_hash`]), which stands in the head, and is held to it when it is
/// read ([`crate::head::Stated::parsed_shows`]): a load does not read it, and so does not pay for it. The rest of the body is
/// hashed whatever bytes it holds. One function of the file's bytes.
pub fn digest_of(bytes: &[u8]) -> String {
    // (two writers make this sum by themselves, piece by piece: `sealed`, and `Pack::encode` for a file of records.
    // The three change together)
    let mut h = Xxh64::new();
    let mut pos = 0;
    let mut skipped = false;
    let mut lists = Lists::default();
    while pos < bytes.len() && bytes[pos..].starts_with(b"--@ ") {
        let end = line_end(bytes, pos);
        let line = &bytes[pos..end];
        let is_body_line = line.starts_with(b"--@ body ");
        if !skipped && line.starts_with(b"--@ digest ") {
            skipped = true;
        } else {
            h.update(line);
            lists.note(line);
        }
        pos = end;
        if is_body_line {
            break;
        }
    }
    for part in lists.around_what_is_shown(&bytes[pos..]) {
        h.update(part);
    }
    written(h)
}

/// A checksum as a `head` or `digest` line carries it.
pub fn written(h: Xxh64) -> String {
    format!("xxh64:{:016x}", h.finish())
}

/// The first two lines of a checked file, by which it is told from any other: the second, `seal`, has the SHA-256 of all that the file says. The writer alone makes it. (An author can write two
/// texts whose files have one checksum, and can have a file hold another's lines further down. Nothing of theirs stands before this line.)
pub fn seal_of(bytes: &[u8]) -> Option<&[u8]> {
    let second = line_end(bytes, 0);
    (bytes[second..].starts_with(b"--@ seal ")).then(|| &bytes[..line_end(bytes, second)])
}

const HEAD_KEY: &[u8] = b"\n--@ head ";

/// The `head` line of a checked file, or of its head alone: the checksum of all that stands before it.
pub fn head_line(bytes: &[u8]) -> Option<&[u8]> {
    let at = 1 + (bytes.windows(HEAD_KEY.len())).position(|w| w == HEAD_KEY)?;
    bytes[at..].split(|&b| b == b'\n').next()
}

/// Whether `head` ([`head_of`]) has the checksum that its last line states.
pub fn has_its_sum(head: &[u8]) -> bool {
    let line = head_line(head).unwrap_or_default();
    let before = head.len().saturating_sub(line.len() + 1);
    line.strip_prefix(&HEAD_KEY[1..]) == Some(head_digest_of(&head[..before]).as_bytes())
}

/// The head of a file: its bytes up to the end of its `head` line. No more is read than the blocks that hold them. A file with no such line is given whole.
pub fn head_of(mut file: impl std::io::Read) -> std::io::Result<Vec<u8>> {
    use std::io::Read;
    const KEY: &[u8] = HEAD_KEY;
    // (`from`: where the search goes on: at the key, once it is found, until its line's end has been read)
    // (room for the first block at once: a vector that grows from nothing is filled in many short reads)
    let (mut bytes, mut block, mut from) = (Vec::with_capacity(8 << 10), 8 << 10, 0);
    loop {
        let got = (&mut file).take(block).read_to_end(&mut bytes)?;
        match (bytes[from..].windows(KEY.len())).position(|w| w == KEY) {
            Some(at) => {
                from += at;
                if let Some(end) = bytes[from + 1..].iter().position(|&b| b == b'\n') {
                    bytes.truncate(from + 1 + end + 1);
                    // (a graph holds thousands of these, and most heads are shorter than the first block)
                    crate::bytes::fit(&mut bytes);
                    return Ok(bytes);
                }
            }
            // (the key may lie across two blocks)
            None => from = bytes.len().saturating_sub(KEY.len() - 1),
        }
        if got == 0 {
            return Ok(bytes);
        }
        block *= 2;
    }
}

/// The digest an artifact's `--@ head` line carries (format 25): the checksum of the lines before it, which are all of the
/// header but the interface line. `head` is those lines' bytes.
pub fn head_digest_of(head: &[u8]) -> String {
    let mut h = Xxh64::new();
    h.update(head);
    written(h)
}

/// The file whose header lines are `lines` (all but the `head`, `digest` and `body` lines, the format's first) and whose
/// body is `body`: the `seal` line ([`seal_of`]) is made anew; the interface line is put after the others, behind the `head` line that seals them; then the
/// `digest` line ([`digest_of`]) and the `body` line.
pub fn sealed(lines: &str, body: &[u8]) -> Vec<u8> {
    let said = (lines.split_inclusive('\n')).filter(|l| !l.starts_with("--@ seal "));
    let (interface, mut head): (Vec<&str>, Vec<&str>) =
        said.partition(|l| l.starts_with("--@ interface "));
    let mut hash = crate::hash::Sha256::new();
    (head.iter().chain(&interface)).for_each(|line| hash.str(line));
    hash.bytes(body);
    let seal = format!("--@ seal {}\n", hash.finish().to_hex());
    head.insert(head.len().min(1), &seal);
    let mut out = head.concat();
    out += &format!("--@ head {}\n", head_digest_of(out.as_bytes()));
    out += &interface.concat();
    let body_line = format!("--@ body {}\n", body.len());
    let mut h = Xxh64::new();
    h.update(out.as_bytes());
    h.update(body_line.as_bytes());
    let mut lists = Lists::default();
    head.iter().for_each(|line| lists.note(line.as_bytes()));
    for part in lists.around_what_is_shown(body) {
        h.update(part);
    }
    out += &format!("--@ digest {}\n", written(h));
    out += &body_line;
    [out.as_bytes(), body].concat()
}

/// The file `bytes` with its `seal`, `head` and `digest` lines made again for the lines and the body that it now has, as whoever
/// can write the cache directory can make them. For tests that forge a file. `None`: it has no `body` line.
pub fn resealed(bytes: &[u8]) -> Option<Vec<u8>> {
    let (mut lines, mut pos) = (String::new(), 0);
    while bytes[pos..].starts_with(b"--@ ") {
        let end = pos + bytes[pos..].iter().position(|&b| b == b'\n')? + 1;
        let line = std::str::from_utf8(&bytes[pos..end]).ok()?;
        pos = end;
        if line.starts_with("--@ body ") {
            return Some(sealed(&lines, &bytes[pos..]));
        }
        if !(line.starts_with("--@ head ") || line.starts_with("--@ digest ")) {
            lines += line;
        }
    }
    None
}
