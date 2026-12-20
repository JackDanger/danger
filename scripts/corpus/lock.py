"""Resolve the corpus: the top crates on crates.io by recent downloads, with their dependencies.

Reads only crates.io's API and its sparse index, never a crate's source. Prints corpus/crates.lock:
one line per crate version, in an order where each crate follows its dependencies.
"""

import argparse
import json
import re
import sys
import time
import urllib.parse
import urllib.request

AGENT = "danger-corpus/1 (compiler compatibility survey)"
TARGET = {
    "unix": True,
    "windows": False,
    "target_os": "linux",
    "target_family": "unix",
    "target_arch": "x86_64",
    "target_pointer_width": "64",
    "target_endian": "little",
    "target_env": "",
    "target_abi": "",
    "target_vendor": "unknown",
    "target_has_atomic": {"8", "16", "32", "64", "ptr"},
}
TRIPLES = {"x86_64-unknown-linux-gnu", "x86_64-unknown-linux-musl"}


def fetch(url):
    request = urllib.request.Request(url, headers={"User-Agent": AGENT})
    for attempt in range(4):
        try:
            with urllib.request.urlopen(request, timeout=30) as response:
                return response.read().decode()
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2 ** attempt)


def top_crates(count):
    names = []
    page = 1
    while len(names) < count:
        query = urllib.parse.urlencode({"sort": "recent-downloads", "per_page": 100, "page": page})
        body = json.loads(fetch(f"https://crates.io/api/v1/crates?{query}"))
        names += [crate["name"] for crate in body["crates"]]
        page += 1
        time.sleep(1)
    return names[:count]


def index_path(name):
    lower = name.lower()
    if len(lower) <= 2:
        return f"{len(lower)}/{lower}"
    if len(lower) == 3:
        return f"3/{lower[0]}/{lower}"
    return f"{lower[:2]}/{lower[2:4]}/{lower}"


_index = {}


def versions(name):
    if name not in _index:
        lines = fetch(f"https://index.crates.io/{index_path(name)}").splitlines()
        _index[name] = [json.loads(line) for line in lines if line.strip()]
    return _index[name]


def parse_version(text):
    core, _, pre = text.partition("+")[0].partition("-")
    parts = [int(part) for part in core.split(".")]
    while len(parts) < 3:
        parts.append(0)
    return tuple(parts[:3]), pre


def allows(requirement, version):
    numbers, pre = parse_version(version)
    if pre:
        return False
    for clause in requirement.split(","):
        clause = clause.strip()
        if not clause or clause == "*":
            continue
        match = re.fullmatch(r"(\^|~|=|>=|<=|>|<)?\s*([0-9*x.]+)(-[0-9A-Za-z.-]+)?", clause)
        if not match:
            return False
        operator = match.group(1) or "^"
        given = [part for part in match.group(2).split(".") if part not in ("*", "x")]
        bound = tuple(int(part) for part in given) + (0,) * (3 - len(given))
        if operator == "^":
            if numbers < bound:
                return False
            if given and bound[0] > 0:
                ok = numbers[0] == bound[0]
            elif len(given) >= 2 and bound[1] > 0:
                ok = numbers[:2] == bound[:2]
            elif len(given) >= 3:
                ok = numbers == bound
            else:
                ok = numbers[: len(given)] == bound[: len(given)]
            if not ok:
                return False
        elif operator == "~":
            if numbers < bound or numbers[: max(1, min(2, len(given)))] != bound[: max(1, min(2, len(given)))]:
                return False
        elif operator == "=":
            if numbers[: len(given)] != bound[: len(given)]:
                return False
        elif operator == ">=" and numbers < bound:
            return False
        elif operator == ">" and numbers <= bound:
            return False
        elif operator == "<=" and numbers > bound:
            return False
        elif operator == "<" and numbers >= bound:
            return False
    return True


def newest(name, requirement="*"):
    candidates = [entry for entry in versions(name) if not entry.get("yanked") and allows(requirement, entry["vers"])]
    if not candidates:
        return None
    return max(candidates, key=lambda entry: parse_version(entry["vers"])[0])


def compatible(a, b):
    major_a, major_b = parse_version(a)[0], parse_version(b)[0]
    if major_a[0] != major_b[0]:
        return False
    if major_a[0] == 0:
        return major_a[1] == major_b[1] if major_a[1] else major_a == major_b
    return True


def cfg_holds(expression):
    tokens = re.findall(r'[A-Za-z_][A-Za-z0-9_]*|"[^"]*"|[(),=]', expression)
    position = 0

    def take():
        nonlocal position
        position += 1
        return tokens[position - 1]

    def parse():
        word = take()
        if word in ("all", "any", "not") and position < len(tokens) and tokens[position] == "(":
            take()
            values = []
            while tokens[position] != ")":
                values.append(parse())
                if tokens[position] == ",":
                    take()
            take()
            if word == "all":
                return all(values)
            if word == "any":
                return any(values)
            return not values[0]
        if position < len(tokens) and tokens[position] == "=":
            take()
            value = take().strip('"')
            known = TARGET.get(word)
            if isinstance(known, set):
                return value in known
            return known == value
        return TARGET.get(word) is True

    try:
        return parse()
    except (IndexError, KeyError):
        return False


def applies(target):
    if not target:
        return True
    if target.startswith("cfg(") and target.endswith(")"):
        return cfg_holds(target[4:-1])
    return target in TRIPLES


class Node:
    def __init__(self, entry):
        self.entry = entry
        self.name = entry["name"]
        self.version = entry["vers"]
        self.table = dict(entry.get("features") or {})
        self.table.update(entry.get("features2") or {})
        self.features = set()
        self.optional_on = set()
        self.edges = {}


def resolve(roots):
    nodes = {}
    chosen = {}

    def node_for(name, requirement):
        for version in chosen.get(name, []):
            if allows(requirement, version):
                return nodes[(name, version)]
        entry = newest(name, requirement)
        if entry is None:
            return None
        for version in chosen.get(name, []):
            if compatible(version, entry["vers"]):
                return nodes[(name, version)]
        key = (name, entry["vers"])
        nodes[key] = Node(entry)
        chosen.setdefault(name, []).append(entry["vers"])
        return nodes[key]

    work = []
    pending = []

    def enable(node, feature):
        if feature in node.features:
            return
        node.features.add(feature)
        work.append(node)

    root_nodes = []
    for name in roots:
        node = node_for(name, "*")
        if node is None:
            continue
        root_nodes.append(node)
        enable(node, "default")
        work.append(node)

    def dependencies(node):
        return [dep for dep in node.entry["deps"] if dep.get("kind", "normal") == "normal" and applies(dep.get("target"))]

    changed = True
    while changed:
        changed = False
        while work:
            node = work.pop()
            deps = dependencies(node)
            by_alias = {}
            for dep in deps:
                by_alias.setdefault(dep["name"], []).append(dep)
            for feature in list(node.features):
                if feature not in node.table:
                    if feature in by_alias and any(dep.get("optional") for dep in by_alias[feature]):
                        if feature not in node.optional_on:
                            node.optional_on.add(feature)
                            changed = True
                    continue
                for item in node.table[feature]:
                    if item.startswith("dep:"):
                        if item[4:] not in node.optional_on:
                            node.optional_on.add(item[4:])
                            changed = True
                    elif "/" in item:
                        alias, inner = item.split("/", 1)
                        weak = alias.endswith("?")
                        alias = alias.rstrip("?")
                        if alias in by_alias:
                            if not weak and alias not in node.optional_on:
                                node.optional_on.add(alias)
                                changed = True
                            pending.append((node, alias, inner))
                        else:
                            enable(node, alias)
                            enable(node, inner)
                    else:
                        if item not in node.features:
                            enable(node, item)
                            changed = True
            for dep in deps:
                if dep.get("optional") and dep["name"] not in node.optional_on:
                    continue
                target = node_for(dep.get("package") or dep["name"], dep["req"])
                if target is None:
                    continue
                if node.edges.get(dep["name"]) is not target:
                    node.edges[dep["name"]] = target
                    changed = True
                if dep.get("default_features", True):
                    enable(target, "default")
                for feature in dep.get("features") or []:
                    enable(target, feature)
        for node, alias, inner in pending:
            if alias in node.edges:
                before = len(node.edges[alias].features)
                enable(node.edges[alias], inner)
                if len(node.edges[alias].features) != before:
                    changed = True
        pending.clear()
        if changed:
            work.extend(nodes.values())
    return root_nodes, nodes


def ordered(nodes):
    done, order = set(), []

    def visit(node, stack):
        key = (node.name, node.version)
        if key in done or key in stack:
            return
        stack.add(key)
        for target in node.edges.values():
            visit(target, stack)
        stack.discard(key)
        done.add(key)
        order.append(node)

    for node in sorted(nodes.values(), key=lambda node: (node.name, node.version)):
        visit(node, set())
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=200)
    arguments = parser.parse_args()
    roots = top_crates(arguments.count)
    root_nodes, nodes = resolve(roots)
    rank = {(node.name, node.version): index + 1 for index, node in enumerate(root_nodes)}
    print("# name\tversion\tsha256\trank\tfeatures\tdependencies")
    print(f"# The top {arguments.count} crates on crates.io by recent downloads, resolved for x86_64 Linux,")
    print(f"# {time.strftime('%Y-%m-%d')}. rank is a crate's place in that list, or - for a dependency only.")
    for node in ordered(nodes):
        features = sorted(feature for feature in node.features if feature in node.table or feature in node.optional_on)
        edges = sorted(f"{alias}={target.name}@{target.version}" for alias, target in node.edges.items())
        print("\t".join([
            node.name,
            node.version,
            node.entry["cksum"],
            str(rank.get((node.name, node.version), "-")),
            ",".join(features) or "-",
            ",".join(edges) or "-",
        ]))


if __name__ == "__main__":
    sys.exit(main())
