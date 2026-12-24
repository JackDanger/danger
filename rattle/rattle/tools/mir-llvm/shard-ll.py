#!/usr/bin/env python3
"""Split a monolithic LLVM IR (.ll) file into N parallel-compilable shards.

Promotes `internal` and `private` definitions to external linkage so functions
and globals referenced across shards link cleanly with `ld.lld -r` or `cc`.
"""

import argparse
import os
import re
import sys

DEF_HEAD_RE = re.compile(r"^(define|declare)\s+")
GLOBAL_RE = re.compile(r"^(@(?:\"[^\"]+\"|[A-Za-z0-9_.$\-]+))\s*=\s*(.*)$")
LINKAGE_RE = re.compile(r"^(?:internal|private)\s+")
FUNC_NAME_RE = re.compile(r"(@(?:\"[^\"]+\"|[A-Za-z0-9_.$\-]+))\s*\(")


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
    chunk = (len(funcs) + n - 1) // n
    common_header = "".join(header)
    all_func_decls = func_decls
    common_footer = "".join(footer)

    print(
        f"shard-ll: header={len(header)} globals={len(globals_defs)} "
        f"funcs={len(funcs)} shards={n}",
        file=sys.stderr,
    )

    for s in range(n):
        start = s * chunk
        end = min(len(funcs), start + chunk)
        shard_funcs = funcs[start:end]
        shard_path = os.path.join(out_dir, f"shard_{s:02d}.ll")
        with open(shard_path, "w", encoding="utf-8", errors="surrogateescape") as out:
            out.write(common_header)
            if s == 0:
                out.writelines(globals_defs)
            else:
                out.writelines(globals_decls)
            for fn in shard_funcs:
                out.writelines(fn)
            # Emit declare lines only for functions not defined in this shard.
            defined_names = set()
            for fn in shard_funcs:
                m = FUNC_NAME_RE.search(fn[0])
                if m:
                    defined_names.add(m.group(1))
            for d in all_func_decls:
                m = FUNC_NAME_RE.search(d)
                if m and m.group(1) in defined_names:
                    continue
                out.write(d)
            out.write(common_footer)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="Path to monolithic .ll file")
    parser.add_argument("out_dir", help="Directory to write shard_*.ll files")
    parser.add_argument("--shards", type=int, default=32, help="Number of shards (default: 32)")
    args = parser.parse_args()
    split_ir(args.input, args.out_dir, args.shards)


if __name__ == "__main__":
    main()
