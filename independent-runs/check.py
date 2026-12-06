"""Check IOCT certificates and refute false negative decisions by enumeration."""

import json
import sys
from itertools import combinations
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from runs.check import bipartite, check, read_graph


def check_independent(n, k, edges, answer):
    if answer["yes"]:
        check(n, k, edges, answer)
        colors = answer["colors"]
        if any(colors[u] is None and colors[v] is None for u, v in edges):
            raise ValueError("adjacent deletions")
        return

    if n < 0 or k < 0 or type(answer["yes"]) is not bool:
        raise ValueError("invalid size, budget or decision")
    adj = [[] for _ in range(n)]
    for u, v in edges:
        if not (0 <= u < n and 0 <= v < n and u != v):
            raise ValueError(f"invalid edge {(u, v)}")
        adj[u].append(v)
        adj[v].append(u)

    # A smaller independent set need not extend to one of size k.
    for size in range(min(n, k) + 1):
        for subset in combinations(range(n), size):
            deleted = set(subset)
            if any(u in deleted and v in deleted for u, v in edges):
                continue
            if bipartite(adj, deleted):
                raise ValueError(f"false NO, deleting {subset} works")


if __name__ == "__main__":
    results = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "results.jsonl"
    inputs = {p.name: p for p in (results.parent / "examples").glob("*.txt")}
    count = len(inputs)
    for line in results.read_text(encoding="utf-8-sig").splitlines():
        answer = json.loads(line)
        check_independent(*read_graph(inputs.pop(answer["file"])), answer)
    if not count or inputs:
        raise ValueError(f"incomplete run, remaining inputs {list(inputs)}")
    print(f"Verified {count} IOCT decisions and all YES certificates.")
