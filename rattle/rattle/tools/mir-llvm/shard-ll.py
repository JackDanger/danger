#!/usr/bin/env python3
"""Split a monolithic LLVM IR (.ll) file into N parallel-compilable shards.

Promotes `internal` and `private` definitions to external linkage so functions
and globals referenced across shards link cleanly with `ld.lld -r` or `cc`.
"""

import argparse
import hashlib
import os
import re
import sys

DEF_HEAD_RE = re.compile(r"^(define|declare)\s+")
GLOBAL_RE = re.compile(r"^(@(?:\"[^\"]+\"|[A-Za-z0-9_.$\-]+))\s*=\s*(.*)$")
LINKAGE_RE = re.compile(r"^(?:internal|private)\s+")
FUNC_NAME_RE = re.compile(r"(@(?:\"[^\"]+\"|[A-Za-z0-9_.$\-]+))\s*\(")
SYM_REF_RE = re.compile(r"@(?:\"[^\"]+\"|[A-Za-z0-9_.$\-]+)")
META_REF_RE = re.compile(r"!([0-9]+)\b")
META_DEF_RE = re.compile(r"^!([0-9]+)\s*=")


def strip_private_linkage(line: str) -> str:
    return LINKAGE_RE.sub("", line, count=1)


def make_global_decl(line: str) -> str:
    m = GLOBAL_RE.match(line)
    if not m:
        return line
    name, rest = m.group(1), m.group(2)
    rest = strip_private_linkage(rest)
    # An already-external declaration, such as `@x = external global i32`: drop
    # the leading `external` so the single `external` below is written once.
    if rest.startswith("external "):
        rest = rest[len("external "):]
    # Strip initializer after the type for external declarations.
    # For global/constant with initializer, keep up to the type.
    if rest.startswith("thread_local"):
        rest = re.sub(r"^thread_local(?:\([^)]*\))?\s+", "", rest)
        tl = "thread_local "
    else:
        tl = ""
    if rest.startswith("unnamed_addr "):
        rest = rest[len("unnamed_addr "):]
    elif rest.startswith("local_unnamed_addr "):
        rest = rest[len("local_unnamed_addr "):]
    for kind in ("constant ", "global "):
        if rest.startswith(kind):
            body = rest[len(kind):]
            # Strip trailing section/align/comdat attributes and initializer.
            # Find the first top-level space after the type.
            depth = 0
            in_str = False
            i = 0
            while i < len(body):
                ch = body[i]
                if ch == '"' and (i == 0 or body[i - 1] != "\\"):
                    in_str = not in_str
                elif not in_str:
                    if ch in "{[(<":
                        depth += 1
                    elif ch in "}])>":
                        depth = max(0, depth - 1)
                    elif ch == " " and depth == 0:
                        break
                i += 1
            ty = body[:i]
            return f"{name} = external {tl}{kind}{ty}\n"
    return f"{name} = external {rest}\n"


def split_ir(input_path: str, out_dir: str, num_shards: int) -> None:
    os.makedirs(out_dir, exist_ok=True)
    header: list[str] = []
    globals_defs: list[str] = []
    globals_decls: list[str] = []
    funcs: list[list[str]] = []
    func_decls: list[str] = []
    footer: list[str] = []

    with open(input_path, "r", encoding="utf-8", errors="surrogateescape") as f:
        in_func = False
        cur_func: list[str] = []
        seen_body = False
        for line in f:
            if in_func:
                cur_func.append(line)
                if line.rstrip() == "}":
                    funcs.append(cur_func)
                    cur_func = []
                    in_func = False
                continue

            if line.startswith("define "):
                seen_body = True
                rewritten = re.sub(r"^define\s+(?:internal|private)\s+", "define ", line)
                cur_func = [rewritten]
                in_func = True
                # Build matching declaration for other shards.
                sig = rewritten.rstrip()
                if sig.endswith("{"):
                    sig = sig[:-1].rstrip()
                # Strip attributes that are invalid on declare.
                func_decls.append("declare " + sig[len("define "):] + "\n")
                continue

            if line.startswith("declare "):
                seen_body = True
                func_decls.append(re.sub(r"^declare\s+(?:internal|private)\s+", "declare ", line))
                continue

            if line.startswith("@"):
                seen_body = True
                rewritten = re.sub(r"=\s*(?:internal|private)\s+", "= ", line, count=1)
                globals_defs.append(rewritten)
                globals_decls.append(make_global_decl(rewritten))
                continue

            if line.startswith("attributes #") or line.startswith("!"):
                footer.append(line)
                continue

            if not seen_body:
                header.append(line)
            else:
                # Type defs or blank lines between declarations.
                if line.strip().startswith("%"):
                    header.append(line)

    n = max(1, min(num_shards, max(1, len(funcs))))
    common_header = "".join(header)

    global_decl_map: dict[str, str] = {}
    for d in globals_decls:
        m = GLOBAL_RE.match(d)
        if m:
            global_decl_map[m.group(1)] = d

    func_decl_map: dict[str, str] = {}
    for d in func_decls:
        m = FUNC_NAME_RE.search(d)
        if m:
            func_decl_map[m.group(1)] = d

    attr_lines: list[str] = []
    meta_defs: dict[str, str] = {}
    for line in footer:
        m = META_DEF_RE.match(line)
        if m:
            meta_defs[m.group(1)] = line
        else:
            attr_lines.append(line)
    common_attrs = "".join(attr_lines)

    # Bucket functions deterministically by symbol name so edits in one crate
    # only perturb the shards holding changed functions.
    buckets: list[list[tuple[str, list[str]]]] = [[] for _ in range(n)]
    seen_funcs: set[str] = set()
    dup_funcs = 0
    for idx, fn in enumerate(funcs):
        m = FUNC_NAME_RE.search(fn[0])
        name = m.group(1) if m else f"__anon_{idx}"
        if name in seen_funcs:
            dup_funcs += 1
            continue
        seen_funcs.add(name)
        h = int.from_bytes(hashlib.blake2b(name.encode("utf-8", errors="surrogateescape"), digest_size=8).digest(), "little")
        buckets[h % n].append((name, fn))

    print(
        f"shard-ll: header={len(header)} globals={len(globals_defs)} "
        f"funcs={len(funcs)} dup={dup_funcs} shards={n}+globals",
        file=sys.stderr,
    )

    def write_referenced_footer(out, refs_meta: set[str]) -> None:
        out.write(common_attrs)
        if refs_meta:
            # Close transitive metadata references (e.g. !0 -> !1)
            queue = list(refs_meta)
            seen = set(refs_meta)
            while queue:
                mid = queue.pop()
                line = meta_defs.get(mid)
                if line:
                    for sub in META_REF_RE.findall(line):
                        if sub not in seen:
                            seen.add(sub)
                            queue.append(sub)
            for mid in sorted(seen, key=int):
                line = meta_defs.get(mid)
                if line:
                    out.write(line)

    # Dedicated globals shard so global definitions don't bloat shard_00.
    globals_path = os.path.join(out_dir, "shard_globals.ll")
    globals_body = "".join(globals_defs)
    defined_globals = set(global_decl_map.keys())
    g_refs = set(SYM_REF_RE.findall(globals_body)) - defined_globals
    with open(globals_path, "w", encoding="utf-8", errors="surrogateescape") as out:
        out.write(common_header)
        out.write(globals_body)
        for sym in sorted(g_refs):
            decl = func_decl_map.get(sym)
            if decl:
                out.write(decl)
        write_referenced_footer(out, set(META_REF_RE.findall(globals_body)))

    for s in range(n):
        bucket = buckets[s]
        if not bucket:
            continue
        bucket.sort(key=lambda pair: pair[0])
        defined_names = {name for name, _ in bucket}
        body_parts: list[str] = []
        for _, fn in bucket:
            body_parts.extend(fn)
        body = "".join(body_parts)
        refs = set(SYM_REF_RE.findall(body)) - defined_names
        meta_refs = set(META_REF_RE.findall(body))

        shard_path = os.path.join(out_dir, f"shard_{s:02d}.ll")
        with open(shard_path, "w", encoding="utf-8", errors="surrogateescape") as out:
            out.write(common_header)
            for sym in sorted(refs):
                gdecl = global_decl_map.get(sym)
                if gdecl:
                    out.write(gdecl)
            out.write(body)
            for sym in sorted(refs):
                fdecl = func_decl_map.get(sym)
                if fdecl:
                    out.write(fdecl)
            write_referenced_footer(out, meta_refs)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="Path to monolithic .ll file")
    parser.add_argument("out_dir", help="Directory to write shard_*.ll files")
    parser.add_argument("--shards", type=int, default=32, help="Number of shards (default: 32)")
    args = parser.parse_args()
    split_ir(args.input, args.out_dir, args.shards)


if __name__ == "__main__":
    main()
