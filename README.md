# Odd Cycle Transversal in Subexponential Parameterized Time

Can we decide whether deleting at most $k$ vertices makes a general graph bipartite in time subexponential in $k$? **Yes.** Two Lean theorems establish this bound for Odd Cycle Transversal (vertex deletion) and Edge Bipartization (edge deletion). Each gives a fixed deterministic multitape Turing machine for finite undirected simple graphs and counts its transitions up to the first halt.

- [Preprint](paper.pdf) · [LaTeX source](paper.tex)
- [Unconditional theorems](OCT/Unconditional.lean)
- [Mathematical proof](PROOF.md) · [Section-by-section guide to the Lean proofs](FORMALIZATION.md)
- [Separate research note on Independent OCT](IOCT.md)
- [Executable examples and results](#running-the-examples)

## Author and AI contributions

I publish under my GitHub username [SiliconRaven](https://github.com/SiliconRaven). I selected the problem and directed the research.

- **Codex GPT 6.2 Astra** completed the mathematical proof and its Lean 4 formalization. Codex also ran the build and kernel replay and revised the manuscript.
- **Antigravity Gemini 4 Neon** wrote the paper.

I have not independently checked every step of the mathematical argument. The preprint has not been peer reviewed. Priority for the results has not been established.

## Results

Let $n$ be the number of vertices and $k$ the deletion budget, encoded in binary. Both unconditional theorems give the worst-case running time

$$
(n+2)^{O(1)}\,2^{O(k(\log\log k)^{3/2}/(\log k)^{1/4})}
=(n+2)^{O(1)}\,2^{o(k)}.
$$

The displayed exponent applies for sufficiently large $k$. The Lean theorems also cover small budgets, the empty graph and $k\ge n$. The halt bit gives the correct yes-or-no answer. On a yes-instance the vertex algorithm outputs a deletion set and a two-coloring of the remaining graph. The edge algorithm outputs a set of edges to delete from the original graph.

These results answer the vertex and edge deletion parts of [Question 1 in §13 of *After ETH*](https://arxiv.org/html/2612.03668v1#S13). The third problem, Independent Odd Cycle Transversal (IOCT), requires that no two deleted vertices be adjacent. Whether IOCT admits a running time subexponential in the budget remains open. The [companion note](IOCT.md) proves that such an algorithm exists if and only if one exists for independent vertex cuts between two fixed terminals in bipartite graphs. If the sublinear exponent has a computable convergence threshold, either algorithm would make Clique fixed-parameter tractable.

**Unconditional** means that neither theorem assumes the existence of another algorithm. The proofs use Lean's three standard axioms and proved library theorems. This project constructs the cut-covering algorithm and derives the SAT algorithm from a pinned version of [CSLib Frontier's model-counting theorem](https://github.com/cslib-community/cslib-frontier/blob/225558fa01522cc77217ded9ca1f576067756409/CslibFrontier/Computability/Complexity/FineGrained/CountingNativeModelCount.lean). The export and kernel replay include these dependencies.

The [earlier reduction](OCT/Result.lean) also gives a sharper bound. A 3-SAT exponent of $O(N\log\log N/\sqrt{\log N})$ on $N$ variables would lower the OCT exponent to $O(k\log\log k/(\log k)^{1/4})$. The SAT theorem used here has a squared $\log\log N$ factor, so **the sharper bound remains conditional in this Lean formalization**.

## How the algorithm avoids enumerating all colorings

Add vertices one at a time. Whenever a deletion set $W$ of size $m=k+1$ makes the current graph bipartite, try to find a solution using one fewer deletion. Fix a two-coloring of $H=G-W$.

1. **Turn the coloring constraints into a cut.** Imagine restoring $r$ vertices of $W$ and giving them a proper coloring. Some neighbors in $H$ must keep their colors and others must switch. At most $r-1$ deletions are available to separate the two kinds of demands. Represent each demand by a terminal that may itself be deleted. Deleting the corresponding restored vertex instead costs no more.
2. **Choose a minimum cut for the proof.** If compression succeeds, consider a successful choice that restores as few vertices as possible. Its minimum cut has size exactly $r-1$, and every minimum cut lies entirely in the interior. [Deterministic cut covering](https://arxiv.org/html/2609.29141v1) shrinks the network to $O(m^3)$ vertices while preserving the minimum cut value for every coloring. In this smaller network, choose a minimum cut $X$ that minimizes the set reachable from the source side. The algorithm needs to know neither the successful coloring nor $X$.
3. **Keep the small subsets of the same cut.** Build a path matrix from each end of the network. Extra vertex copies on the source side rule out vertices beyond the cut. In the reverse matrix, the order of vanishing at $z=0$ distinguishes vertices of $X$ from those on the source side. A suitable order of elimination gives a short list containing every $j$-element subset of $X$. See §§3–6 of the [proof](PROOF.md).
4. **Cover the entire cut.** Stop building lists at layer $b$. For each small subset of a list member, look at the members containing that subset. Vertices that occur often enough among them form a candidate region. If a vertex of $X$ is missing from the region, requiring that vertex shrinks the list by a large factor. Within $b$ steps the region must cover $X$. Enumerating subsets of list members lets the algorithm find such a region without knowing $X$.
5. **Check each candidate with a small SAT instance.** Allow deletions only in $W$ and one candidate region. In each bipartite component outside these sets, pairwise compatibility of the coloring demands suffices. No variables are needed for the component's vertices. The SAT instance checks the solution on the original graph.

There are $2^{O(b\log(2m/b))}$ candidate regions. Each SAT instance uses $O(m^2/b)$ variables. Choosing $b$ on the order of $m\sqrt{\log\log m}/(\log m)^{1/4}$ gives the unconditional bound above. Section 11 of the proof describes the deterministic cut-covering construction and the use of the SAT model counter.

## Running the examples

Run the commands from the repository root. The first line of a graph file contains `n k`. Each subsequent line gives the two endpoints of an undirected edge, numbered from zero. The programs print one JSON record per line. For vertex deletion, `colors` is indexed by the original vertex number. A `null` entry denotes a deleted vertex, and 0 and 1 denote the two colors.

The first command below uses a local portable Lean installation. If you use elan, skip that line and run `lake exe cache get` before `lake build`.

~~~powershell
$env:Path = (Resolve-Path '.\.tools\lean-4.37.0-rc1-windows\bin').Path + ';' + $env:Path
lake build
lake env lean --run MatrixRun.lean --general 1 full-runs/examples/bowtie.txt full-runs/examples/k4.txt
lake env lean --run RunEdges.lean edge-runs/examples/bowtie-k2.txt
~~~

General-graph mode uses iterative compression to produce the boundary and coloring. The argument `1` sets the subset layer $b$. The program uses matrices only for small instances. For $b=1$ it allows up to 3 boundary vertices and 4 interior vertices. For $b=2$ the limits are 2 and 3, respectively. If a limit is exceeded, a label check fails, or no smaller region yields a solution, the program runs an exact SAT search over the entire interior. It writes the trace to standard error.

The [decision agreement theorem](RunAgreement.lean) proves that general-graph mode and the machine with the subexponential time bound give the same decision on every input graph. **The example programs use an exact SAT search that can take exponential time. Their timings do not measure or establish the theoretical machine's running time.** The repository does not export that machine's full transition table.

| Mode | Runs | Results |
|---|---:|---|
| [General-graph matrix mode](full-runs/results.jsonl) | 4 | Both labelings of the bowtie graph gave the unique one-vertex solution. K₄ had no solution with budget 1. Of [12 compression steps with 20 region queries](full-runs/trace.jsonl), 7 used nonempty matrices and 1 exceeded a size limit. |
| [Single matrix compression](matrix-runs/results.jsonl) | 4 | Includes a case with $b=2$ and one where elimination discards a nonzero column. The program retains the entire interior graph, checks small integer labels individually and records the transfer polynomials and lists. |
| [Full-region vertex deletion baseline](runs/results.jsonl) | 9 | The Petersen graph had no solution with budget 2 and a solution with budget 3. The two interpreted runs took about 294 seconds and 0.99 seconds, respectively. |
| [Edge deletion](edge-runs/results.jsonl) | 6 | The bowtie graph and K₄ each required 2 edge deletions. The 5-cycle required 1. |

The 23 runs include repeated graphs with different budgets or implementations. Independent Python checkers read the inputs and results. For yes-instances they check the deletion budget and the coloring on every retained edge. For no-instances they enumerate all deletion sets within budget. This check is practical only on small graphs.

~~~powershell
python -B runs/check.py
python -B runs/check.py full-runs/results.jsonl
python -B runs/check.py matrix-runs/results.jsonl
python -B edge-runs/check.py
~~~

## Replaying the proofs

The [toolchain file](lean-toolchain) and [Lake manifest](lake-manifest.json) pin all versions. The first build also compiles CSLib's SAT dependencies.

The [audit in OCT.lean](OCT.lean) checks that the main theorems and the two algorithm existence theorems start with existential quantifiers. The only permitted axioms in their transitive dependencies are `propext`, `Classical.choice` and `Quot.sound`. In PowerShell 7, the following commands export the main theorems, input injectivity, certificate decoding and their dependencies, then replay them from an empty environment.

~~~powershell
New-Item -ItemType Directory -Force .tools | Out-Null
lake env leanexport OCT.Unconditional -- OCT.vertex_subexponential OCT.edge_subexponential OCT.Tape.input_injective OCT.Tape.ValidOutput.positive OCT.Tape.EdgeValidOutput.positive > .tools/unconditional.ndjson
leanchecker --from-export .tools/unconditional.ndjson
~~~

The local replay returned `Lean default kernel accepts the solution`. It used Lean's own kernel. The export is about 632 MB and is kept outside Git.

## License and citation

The [preprint](paper.pdf) and its [LaTeX source](paper.tex) are available under your choice of [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) or the [Apache License 2.0](LICENSE). If you share the paper under CC BY 4.0, credit SiliconRaven, link to the license and indicate any changes.

All other original material in this repository, including the code, Lean proofs and research notes, remains under the [Apache License 2.0](LICENSE). External dependencies and cited materials retain their own licenses.

Please cite the preprint as SiliconRaven, *Odd Cycle Transversal in Subexponential Parameterized Time* (2026).
