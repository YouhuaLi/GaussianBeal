"""Offline packaging checks and independent checks on the Lean audit output."""
import argparse
import csv
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "audit"
MAIN = "HeleniusEndToEnd"
KLEIN = "Conjectures.GaussianBeal.KleinFull"
TARGET = "Conjectures.GaussianBeal.HeleniusUnique"
EXPECTED = [KLEIN, TARGET] + [
    "GaussianBeal.Final." + n for n in ("classification", "oneOrbit", "exactCount", "exactList")
]


def require(condition, error):
    if not condition:
        raise ValueError(error)


def source(name):
    base = ROOT if name == MAIN else ROOT / "src"
    return base.joinpath(*name.split(".")).with_suffix(".lean")


def check_sources():
    with (AUDIT / "sources.tsv").open(encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    pins = {r["module"]: r["sha256"] for r in rows}
    require(len(rows) == len(pins) == 2958, "unexpected source manifest size or duplicate")
    files = set((ROOT / "src").rglob("*.lean")) | {source(MAIN)}
    require(files == {source(n) for n in pins}, "missing or extra proof sources")
    require(len({p.as_posix().casefold() for p in files}) == len(files), "case collision")
    imports = {}
    for name, digest in pins.items():
        path = source(name)
        require(path.resolve() == path, f"symlink in path to {name}")
        data = path.read_bytes()
        require(sha256(data).hexdigest() == digest, f"source changed: {name}")
        # All pinned files have one ordinary module name per import command.
        text = data.decode("utf-8")
        imports[name] = re.findall(r"(?m)^\s*(?:public\s+|meta\s+)?import\s+(?:all\s+)?([\w.]+)", text)
        require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|axiom)\b", text),
                f"unexpected proof token in {name}")
    seen, todo = set(), [MAIN]
    while todo:
        name = todo.pop()
        if name in seen or name.split(".")[0] in ("Init", "Mathlib", "Lean", "Std"):
            continue
        require(name in imports, f"missing import {name}")
        seen.add(name)
        todo.extend(imports[name])
    require(seen == pins.keys(), "manifest contains unreachable modules")
    print(f"PASS: {len(seen)} reachable project modules, matching SHA-256")
    task = json.loads((AUDIT / "route-L.json").read_text())["tasks"][0]
    st = task["statement"]
    require(task["module"] == TARGET, "wrong target")
    require(f"theorem {TARGET} : ({st}) := by" in source(MAIN).read_text(), "endpoint changed")
    require(f"def HeleniusUnique : Prop := ({st})" in source("GBSpec").read_text(),
            "original specification changed")
    require(f"example : ({st}) := {TARGET}" in (ROOT / "Review.lean").read_text(),
            "review does not check the stated theorem")
    print("PASS: the main theorem and independent review match the original statement")


def check_ranges():
    spans = {}
    for i in range(82):
        text = source(KLEIN + f".Part{i:03}").read_text()
        rows = re.findall(r"(?m)^theorem s(\d+) : Span (\d+) (\d+)\s*:=", text)
        require(rows, f"no intervals in part {i}")
        for idx, a, b in rows:
            require(idx not in spans and idx == a and int(a) < int(b), f"bad interval {idx}")
            spans[idx] = (int(a), int(b))
    assembly = source(KLEIN + ".Assemble").read_text()
    refs = re.findall(r"\bs(\d+)\b", assembly)
    require(Counter(refs) == Counter(spans.keys()), "interval references disagree")
    stop = 0
    for idx in refs:
        start, end = spans[idx]
        require(start == stop, f"gap or overlap at {stop}")
        stop = end
    require(len(refs) == 3466 and stop == 1069200, "interval endpoints changed")
    print(f"PASS: {len(refs)} intervals cover [0, {stop})")


def mul(p, q):
    x, y = p
    a, b = q
    return x*a - y*b, x*b + y*a


def power(p, n):
    value = (1, 0)
    for _ in range(n):
        value = mul(value, p)
    return value


def norm(p):
    return p[0]**2 + p[1]**2


def check_table():
    expected = set()
    for i in [-1, 1]:
        a, b, neg = (-2, i), (-2, -i), (2, -i)
        for unit in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
            c = mul(unit, (1, 1))
            expected.update([(3, 3, 4, *a, *b, *c), (3, 4, 3, *neg, *c, *b),
                             (4, 3, 3, *c, *neg, *b)])
    with (AUDIT / "ordered-solutions.tsv").open() as handle:
        rows = list(csv.reader(handle, delimiter="\t"))[1:]
    require(len(expected) == len(rows) == 24, "expected 24 ordered solutions")
    for row in rows:
        values = tuple(map(int, row))
        require(values[:9] in expected, f"duplicate or unexpected entry {row}")
        expected.remove(values[:9])
        x, y, z = values[:3]
        p, q, r = (power(values[3:5], x), power(values[5:7], y), power(values[7:9], z))
        require((p[0]+q[0], p[1]+q[1]) == r, f"invalid entry {row}")
        require((norm(p), norm(q), norm(r)) == values[9:], f"bad norms {row}")
    print("PASS: all 24 distinct ordered solutions recomputed with integer arithmetic")


def check_axioms(text):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
    require([name for name, _ in reports] == EXPECTED, "missing or unexpected axiom report")
    for name, values in reports:
        require({item.strip() for item in values.split(",")} ==
                {"propext", "Classical.choice", "Quot.sound"}, f"unexpected axioms for {name}")
    print("PASS: six Lean reports contain only propext, Classical.choice and Quot.sound")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axioms", type=Path, help="check output from Review.lean")
    args = parser.parse_args()
    try:
        if args.axioms:
            check_axioms(args.axioms.read_text())
        else:
            check_sources()
            check_ranges()
            check_table()
    except (ValueError, OSError) as exc:
        sys.exit(f"FAIL: {exc}")
