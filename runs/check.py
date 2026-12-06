"""Independently check OCT answers with Python's standard library."""

import json
import sys
from itertools import combinations
from pathlib import Path


def read_graph(path):
    rows = (tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()
            if line.strip())
    n, k = next(rows)
    return n, k, list(rows)


def bipartite(adj, deleted):
    color = {}
    for root in range(len(adj)):
        if root in deleted or root in color:
            continue
        color[root] = 0
        pending = [root]
        while pending:
            u = pending.pop()
            for v in adj[u]:
                if v in deleted:
                    continue
                if v not in color:
                    color[v] = 1 - color[u]
                    pending.append(v)
                elif color[v] == color[u]:
                    return False
    return True


def check(n, k, edges, answer):
    if n < 0 or k < 0 or type(answer["yes"]) is not bool:
        raise ValueError("invalid size, budget or decision")
    adj = [[] for _ in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError(f"invalid edge {(u, v)}")
        adj[u].append(v)
        adj[v].append(u)

    if answer["yes"]:
        colors = answer["colors"]
        if not isinstance(colors, list) or len(colors) != n or colors.count(None) > k:
            raise ValueError("invalid certificate size or deletion count")
        for u, c in enumerate(colors):
            if c is None:
                continue
            if type(c) is not int or c not in (0, 1):
                raise ValueError(f"invalid color at vertex {u}")
            if any(colors[v] == c for v in adj[u]):
                raise ValueError(f"monochromatic edge at vertex {u}")
    else:
        # Further deletions preserve bipartiteness, so this tests every feasible budget.
        for deleted in combinations(range(n), min(n, k)):
            if bipartite(adj, set(deleted)):
                raise ValueError(f"false NO, deleting {deleted} works")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    results = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "results.jsonl"
    inputs = {p.name: p for p in (results.parent / "examples").glob("*.txt")}
    count = len(inputs)
    for line in results.read_text(encoding="utf-8-sig").splitlines():
        answer = json.loads(line)
        graph = inputs.pop(answer["file"])
        check(*read_graph(graph), answer)
    if not count or inputs:
        raise ValueError(f"incomplete run, remaining inputs {list(inputs)}")
    print(f"Verified {count} OCT decisions and all YES certificates.")
