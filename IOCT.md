# Equivalence and a conditional lower bound for Independent Odd Cycle Transversal

**Unconditional equivalence.** Independent Odd Cycle Transversal (IOCT) on general graphs has a deterministic $2^{o(k)}n^{O(1)}$ decision algorithm if and only if the independent vertex cut problem between two fixed terminals on bipartite graphs has such an algorithm. Both time bounds are parameterized by the deletion budget $k$. The terminals cannot be deleted, and the equivalence holds without a computable convergence threshold.

**Conditional lower bound.** If the subexponential bound for either problem has a computable convergence threshold, then Clique has a fixed-parameter algorithm. By the standard completeness of Clique, this implies $\mathrm{FPT}=\mathrm W[1]$. Thus, assuming $\mathrm{FPT}\ne\mathrm W[1]$, the explicit running-time bound for ordinary OCT in this repository cannot extend to IOCT.

The Lean theorems leave the fixed-parameter tractability of Clique and the implication from Clique tractability to subexponential IOCT undecided. **Whether IOCT unconditionally admits a subexponential algorithm remains unresolved.** [Main Lean theorems](IOCT/Result.lean)

The unconditional results for ordinary OCT and edge bipartization still hold. All three problems were posed together in *After ETH*. The binary-tree selection construction below draws on the paper’s lower bound for minimum-weight 3-SAT. [Unconditional OCT and edge bipartization theorems](OCT/Unconditional.lean) · [*After ETH*, Section 13](https://arxiv.org/html/2612.03668v1#S13) · [Section 12.2](https://arxiv.org/html/2612.03668v1#S12.SS2)

## From Clique to independent vertex deletion

Start with an $n$-vertex graph $G$, where $n\ge1$, and a target clique size $r\le n$. The construction yields a graph that can be made bipartite by deleting at most

$$K=1+r(\lceil\log_2 n\rceil+2)$$

pairwise nonadjacent vertices if and only if $G$ contains $r$ pairwise adjacent vertices. For $r>0$, the constructed graph has ordinary OCT optimum exactly **2**.

Treat deletion as a third color, D. Independence is equivalent to forbidding D at both ends of an edge. Call the two remaining colors 0 and 1. Attach $K+1$ triangles to an anchor vertex $z$ so that they share only $z$. Keeping $z$ would require deleting at least $K+1$ other vertices. Hence $z$ must have color D, and all its neighbors must be kept.

Create two adjacent reference vertices $t_0,t_1$ and $r$ perfect binary trees of height $h=\lceil\log_2 n\rceil$. Represent each tree node by a pair of adjacent signal vertices. Join the reference vertices and all signal vertices to $z$. By swapping the two colors if needed, we may give the reference vertices colors 0 and 1, respectively. A signal pair is active when its colors are reversed relative to the reference pair. Join signal vertex 0 of each root to $t_0$ to force every root to be active.

Each branch uses two adjacent intermediate vertices to transmit the signal. The left intermediate vertex joins signal vertex 0 of the parent to signal vertex 0 of its left child. The right intermediate vertex joins signal vertex 1 of the parent to signal vertex 1 of its right child. If a child’s state differs from its parent’s, the intermediate vertex linking them must have color D. The two intermediate vertices are adjacent, so at most one can have color D. At least one child therefore inherits its parent’s state, and **every tree has an active leaf**.

Each leaf has two nonadjacent marker vertices. Its marker $b$ is adjacent to its signal vertex $b$ and to $t_b$. Both markers of an active leaf must have color D. Leaf indices map to vertices of $G$, with indices above $n-1$ mapped to the last vertex. For two leaves in different trees whose original vertices are nonadjacent, join marker 0 of the first leaf to marker 1 of the second. The graph has no loops, so choosing the same original vertex in two trees also creates a conflict.

- **Recover a clique from a feasible deletion set.** Choose an active leaf from each tree. Their markers all have color D, so no conflict edge joins those markers. The corresponding original vertices form a clique of size $r$.
- **Build a feasible deletion set from a clique.** In each tree, make only the path to the chosen leaf active. At each level, delete the intermediate vertex leading to the other child, then delete both markers of the chosen leaf. Give each surviving intermediate vertex and marker the color opposite to its signal vertices. Conflict edges between inactive leaves join vertices of different colors. The total cost is exactly $1+r(h+2)$.

Deleting the adjacent vertices $z,t_0$ gives an ordinary OCT. Their adjacency makes that set invalid for IOCT. The constructed graph’s vertex count plus 2 is at most $(n+2)^5$. Lean also proves a uniform polynomial-time bound for transforming the entire input string.

## Why the time bound matters

Suppose the IOCT machine first halts within $(m+2)^d 2^{g(K)}$ steps, where $m$ is the constructed graph’s vertex count. For each $r$, choose a threshold $D(r)$ such that every $K\ge D(r)$ satisfies

$$g(K)\le K/(6(r+1)).$$

At or above the threshold, substituting the constructed value of $K$ bounds the exponential factor by $n+2$. Below the threshold, use $g(K)\le K+B$ for a fixed constant $B$. Even after accounting for polynomial simulation overhead, a single Clique decision machine handles all $r,n$ in time at most $F(r)(n+2)^a$.

| IOCT time assumption | Consequence in Lean |
|---|---|
| $g(K)/K\to0$ | A fixed Clique decision machine with a fixed polynomial degree $a$. The proof gives no computability guarantee for the multiplier $F$. |
| The threshold $D$ above is computable | The multiplier $F$ is computable, giving a fixed-parameter algorithm for Clique in the usual sense. |
| $g$ satisfies this repository’s explicit quantitative bound for ordinary OCT | A computable $D$ exists by the formal proof, giving the same fixed-parameter consequence. |

The completeness of Clique is a standard result in complexity theory. The Lean conclusion gives a Clique decision machine and a bound on its first halting time directly, without defining or assuming anything about $\mathrm W[1]$.

## The lower bound with just two fixed terminals

The same Clique barrier applies to the bipartite version with fixed terminals. The terminals have labels 0 and 1, and every other vertex may be deleted. Redirect the root connections to the source and use the first copy of the original reference vertex $t_0$ as the sink. Give each signal vertex and reference vertex $K+1$ copies with identical neighborhoods so at least one of each group survives. Taking the XOR of each ordinary color with its vertex’s bipartition label turns a valid coloring into labels for the two sides of the cut. Adjacent surviving vertices must then be on the same side, and adjacent vertices still cannot both be deleted. The other selection constraints and the budget carry over. The constructed graph’s size plus 2 is at most $(n+2)^{10}$. [Fixed-terminal lower bound](IOCT/PinnedBarrier.lean)

The budget is essential. For two nonadjacent fixed terminals in a bipartite graph, deleting every neighbor of the source gives an independent cut when the number of deletions is unrestricted. If the terminals are adjacent, the edge between them survives. The one-pair lemma and counterexample show why hardness of general list homomorphism to $C_6$ alone cannot establish hardness for the unbudgeted problem. [One-pair lemma and counterexample](IOCT/Gap.lean)

## The two reductions

The equivalence concerns uniform subexponential decision algorithms. Each algorithm uses one fixed deterministic multitape Turing machine for all inputs and counts steps to the first halt. For the fixed-terminal problem, the machine only needs to be correct on bipartite inputs whose two terminals have labels 0 and 1.

### Using IOCT to find a fixed-terminal independent cut

Make a reference copy of the bipartite graph $G$ and prevent deletion of any vertex in the copy. Join the original source to its reference counterpart by an edge. Join the original sink to its counterpart by a path of length two. The source must then have opposite colors in the two copies, and the sink must have the same color in both.

Attach $n+2$ triangles to a new anchor and join it to every reference vertex, both original terminals, and the midpoint of the new path. Set the budget to $\min(k,n)+1$. The anchor must be deleted, and independence keeps every neighbor. Along any surviving original edge, the endpoints must agree on whether their colors are flipped relative to the reference coloring. The source and sink have different flip bits, so they are separated. Conversely, given an independent cut, flipping the colors in the source’s connected component satisfies the constraints. The construction outputs $4n+6$ vertices and does not require computing a bipartite coloring in advance. [Graph-theoretic proof](IOCT/Forward.lean) · [Machine-time proof](IOCT/ForwardTime.lean)

### Using a fixed-terminal independent cut to solve IOCT

Use the unconditional subexponential algorithm for ordinary OCT to find a deletion set $W$ and a coloring of the remaining graph. An infeasible ordinary OCT instance is also infeasible for IOCT. Otherwise, keep the bipartition of the remaining graph. Replace each vertex of $W$ with a gadget with one port on each side so every original edge can connect opposite sides.

The gadget uses two groups of six-cycles and copies with identical neighborhoods to force the two ports to represent the same state. Either retained color costs 5 deletions. The deleted state costs 6. Adjacency to a terminal can forbid a retained color, and using more identical copies than the budget allows can forbid deletion. This leaves just two genuinely undeletable terminals in the new graph. The new budget is $\min(k,n)+5|W|\le6k$. The extra deletion for a port state counts exactly one deleted original vertex. Deleting two adjacent original vertices would delete both endpoints of an edge in the new graph, violating independence. [Six-cycle construction](IOCT/ReverseGadget.lean) · [Budget and feasibility](IOCT/Reverse.lean) · [Machine-time proof](IOCT/ReverseTime.lean)

Both reductions run without passing an unknown rate function or deadline to the machine. The running-time analysis takes the maximum exponent over $0\le j\le6k+1$ to account for budget changes and nonmonotone rates. If the original exponent is $o(j)$, this maximum is still $o(k)$. Simulation and restarting incur only fixed-degree polynomial overhead. [Running-time proof](IOCT/RestartBound.lean)

## Why covering every optimum is too expensive

Remove the conflict edges between leaves and set $r=h$. Each tree offers $2^h$ choices, and every combination attains the minimum independent deletion budget. A candidate region of size $s$ contains the selected markers for at most $s^r$ combinations. Even if the regions only need to cover the part of each optimum outside a specified ordinary OCT, at least $2^{hr}/s^r$ regions are required. If $s$ is any fixed polynomial in the budget, the construction needs $2^{K-o(K)}$ regions, beyond what any fixed polynomial in the input size can absorb.

This counting bound concerns preserving **every** optimum. A decision algorithm only needs to preserve one solution. The reduction from Clique directly constrains such an algorithm.

## References and verification

- [Problem definitions](IOCT/Basic.lean) · [Tree choices and exact cost](IOCT/Tree.lean) · [Graph construction and optimum](IOCT/Graph.lean)
- [Clique semantics](IOCT/Clique.lean) · [Input transformation](IOCT/Encode.lean) · [Machine-time consequence](IOCT/Barrier.lean) · [Convergence thresholds](IOCT/EffectiveRate.lean)
- [Lower bound for covering all optima](IOCT/Pack.lean) · [Nine-vertex counterexample](IOCT/Gap.lean)
- The runnable small-graph program uses exact SAT search and has no subexponential time guarantee. [Program and experimental results](independent-runs/README.md)

Run `lake build IOCT` in a configured Lean environment. The build automatically checks that the main theorems depend transitively on only `propext`, `Classical.choice`, and `Quot.sound`. In PowerShell 7, you can export the theorems and their dependencies and replay them from an empty environment. [Axiom checks](IOCT.lean)

~~~powershell
lake build IOCT
New-Item -ItemType Directory -Force .tools | Out-Null
lake env leanexport IOCT RunIndependent -- IOCT.subexp_iff_pinned IOCT.conditional_lower_bound IOCT.oct_rate_excluded IOCT.clique_consequence IOCT.Pack.lower_bound IOCT.Selector.ordinary_lower IOCT.Gap.independent_minimum IOCT.Gap.pinned_singletons IOCT.RunIndependent.run_iff > .tools/ioct.ndjson
leanchecker --from-export .tools/ioct.ndjson
python -B independent-runs/check.py
~~~

`subexp_iff_pinned` has no algorithmic assumptions. `conditional_lower_bound` and `oct_rate_excluded` take the hypothesis `¬ CliqueFPT`. `clique_consequence` handles rates without an effective convergence requirement. The machine-time results concern decision algorithms. The runnable graph program can also return witnesses. [Main proof entry point](IOCT/Result.lean)
