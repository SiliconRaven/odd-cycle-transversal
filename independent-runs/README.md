# Small-graph experiments for Independent Odd Cycle Transversal

The implementation adds independence constraints to the ordinary OCT formula for a candidate region. For each adjacent pair $u,v$ in the region, it adds the clause $\neg d_u \lor \neg d_v$. The implementation iterates over ordered pairs, so each undirected edge contributes the same constraint twice. The variable list stays the same, and every vertex outside the region is kept. [RunIndependent.lean](../RunIndependent.lean)

- `IOCT.RunIndependent.formula_width` and `formula_iff` prove that clauses have width at most 3. When the two lists cover their respective vertex types, satisfiability is equivalent to an assignment within the region that meets the deletion budget and independence constraint and extends to a valid coloring. The deletion cost is counted over the region list.
- `IOCT.RunIndependent.run` uses the entire vertex set as the region, lists each vertex exactly once, and calls the exact search. `run_sound` proves that a returned coloring is valid and stays within the deletion budget. `run_iff` proves that for every finite simple graph with numbered vertices and every budget, the program returns a certificate exactly when an independent OCT exists. [RunSAT](../RunSAT.lean)

Both directions of the decision equivalence hold without complexity assumptions. The number of formula variables grows with the graph’s vertex count, and DPLL search can take exponential time. The correctness proof gives no subexponential running-time guarantee in the deletion budget $k$.

## Reproducing the experiments

Run the following commands in PowerShell 7 from the project root. See the project README for the Lean toolchain and dependencies. [Project README](../README.md)

```powershell
lake build +RunIndependent
lake env lean --run RunIndependent.lean (Get-ChildItem independent-runs/examples/*.txt).FullName > independent-runs/results.jsonl
python independent-runs/check.py
```

The first line of each input is `n k`. Each subsequent line gives the endpoints of one undirected edge, with vertex numbering starting at 0. The output has one line per graph. In `colors`, `null` marks a deleted vertex, and 0 and 1 are the colors of the retained vertices. `elapsed_ns` records the measured time to produce the answer. The Python checker verifies certificates edge by edge for feasible graphs. For infeasible graphs, it enumerates independent sets of every size from 0 to $\min(k,n)$ and checks whether deleting each set leaves a bipartite graph. Enumerating sets of exactly the budget size can miss solutions. [Results](results.jsonl) · [Python checker](check.py)

## An ordinary minimum cut can miss an independent solution

The budget-2 and budget-3 inputs use the same graph. Its edges are those of the four triangles $(0,3,5),(1,3,6),(0,4,7),(2,4,8)$, together with the edge $34$. [Budget 2](examples/gap-2.txt) · [Budget 3](examples/gap-3.txt)

The only ordinary OCT of size at most 2 is $\{3,4\}$. Deleting 0 would still require hitting both disjoint triangles $(1,3,6)$ and $(2,4,8)$. Keeping 0 and hitting all four triangles with two vertices forces the choice of 3 and 4. Those two vertices are adjacent, so they cannot both belong to an independent deletion set. With a budget of 3, the program deletes $\{4,5,6\}$.

Alternatively, fix the terminals $W=\{0,1,2\}$, keep all three, and give them color 1. Every other vertex is adjacent to a terminal and must receive color 0 if retained. The deletion set in the interior must therefore cover every edge of $G-W$. The bipartition of $G-W$ is $P=\{3,7,8\}$ and $Q=\{4,5,6\}$. When path endpoints may be deleted, covering every edge is equivalent to cutting every path from $P$ to $Q$. The ordinary minimum cut still has size 2, and the minimum independent cut has size 3.

The remaining examples cover the empty graph, two triangles sharing one vertex with budgets 0 and 1, and $K_4$, which is infeasible even with a budget of 4.

Lean includes separate proofs for this nine-vertex graph. `IOCT.Gap.unique_small` proves that the ordinary optimum is unique. `ordinary_minimum` and `independent_minimum` prove the two budget thresholds. `interior_bipartite`, `fixed_iff_cut`, and `cut_minimum` establish the relation between the fixed-color formulation and the path cut above, along with its thresholds. [IOCT/Gap.lean](../IOCT/Gap.lean)

## Which terminals may be deleted?

The path-cut example has two terminal sets whose vertices may be deleted. Another common convention gives two distinct vertices $s,t$ that must both be kept. For bipartite graphs with an unrestricted deletion budget, `IOCT.Gap.pinned_singletons` proves that such an independent cut exists exactly when $s,t$ are nonadjacent. If they are adjacent, the edge between them survives. Otherwise, deleting $N(s)$ isolates $s$, and bipartiteness ensures that $N(s)$ is independent.

Even when the compatibility relation between endpoint states is $C_6$, the NP-completeness of general list homomorphism does not by itself establish the NP-completeness of independent cut under every terminal convention. A reduction must also show that the constraints of the relevant input can realize the required lists. The neighborhood construction above gives no guarantee that the deletion count is within a specified budget.
