"""Check edge deletions by applying the independent vertex checker at budget zero."""

import json
import sys
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from runs.check import check, read_graph


def check_edges(n, k, edges, answer):
    if k < 0 or any(not (0 <= u < n and 0 <= v < n and u != v) for u, v in edges):
        raise ValueError("invalid budget or edge")
    edges = {tuple(sorted(e)) for e in edges}
    if answer["yes"]:
        pairs = answer["deleted"]
        if not isinstance(pairs, list) or any(type(v) is not int for e in pairs for v in e):
            raise ValueError("invalid edge list")
        deleted = {tuple(e) for e in pairs}
        if not deleted <= edges or not len(deleted) == len(pairs) <= k:
            raise ValueError("invalid deleted edges or count")
        check(n, 0, edges - deleted, answer)
    else:
        # Deleting more edges cannot destroy bipartiteness.
        for deleted in combinations(edges, min(k, len(edges))):
            check(n, 0, edges.difference(deleted), answer)


if __name__ == "__main__":
    results = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "results.jsonl"
    inputs = {p.name: p for p in (results.parent / "examples").glob("*.txt")}
    count = len(inputs)
    for line in results.read_text(encoding="utf-8-sig").splitlines():
        answer = json.loads(line)
        check_edges(*read_graph(inputs.pop(answer["file"])), answer)
    if not count or inputs:
        raise ValueError(f"incomplete run, remaining inputs {list(inputs)}")
    print(f"Verified {count} edge decisions and all YES certificates.")
