# How to check the proof

Start with the closed theorems `OCT.vertex_subexponential` and `OCT.edge_subexponential`, which assert the existence of a machine, a polynomial degree, and a rate function. The build checks the outermost quantifiers of both theorems and their two key dependencies, as well as their transitive axioms. [Unconditional.lean](OCT/Unconditional.lean) · [OCT.lean](OCT.lean)

## Quantifiers of the main theorems

There exist a fixed finite program $M$, a fixed polynomial degree $d$, and a nonnegative function $g$. For every vertex count $n$, undirected simple graph of that size, and binary-encoded budget $k$, $M$ outputs the correct decision bit at its first halt. The graph input is a row-major adjacency matrix that is symmetric with a zero diagonal. `GraphInput.ofGraph_eq` proves that this encoding represents every finite simple graph on numbered vertices exactly. The vertex-deletion objective uses mathlib's `SimpleGraph.induce` and `IsBipartite`.

$$t\le(n+2)^d 2^{g(k)},\qquad g(k)/k\to 0,\qquad
g(k)=O\left(\frac{k(\log\log k)^{3/2}}{(\log k)^{1/4}}\right).$$

Here $t$ is the actual number of transitions taken up to the first halt. Vertex deletion and edge deletion have separate theorems, and their machines and constants may differ.

## Discharging the two assumptions

The parameterized reduction remains available in [OCT/Result.lean](OCT/Result.lean). The proofs below supply all the parameters needed to apply it.

| Required result | Proof |
|---|---|
| Uniform subexponential SAT decision machine | [SatCodec](OCT/SatCodec.lean) converts ordered clauses to CSLib's format and proves that satisfiability and the variable count are preserved. [NativeMachine](OCT/NativeMachine.lean) compiles the underlying transitions. [SatBridge.exists_interpolation](OCT/SatBridge.lean) decides satisfiability by checking whether the exact model count is positive. [CSLib Frontier exact counting theorem](https://github.com/cslib-community/cslib-frontier/blob/225558fa01522cc77217ded9ca1f576067756409/CslibFrontier/Computability/Complexity/FineGrained/CountingNativeModelCount.lean) |
| A single cover containing some minimum cut for every pair of active terminal sets | [Cubic.exists_cover](OCT/Cubic.lean) provides a polynomial-time machine and a cover of size at most $3(\lvert S\rvert+\lvert T\rvert)^3$. |
| From the SAT rate to the OCT rate | [InterpolationRate](OCT/InterpolationRate.lean) proves the bound by choosing a scheduling index so that $2^i$ is approximately $(\log k)^{1/4}/\sqrt{\log\log k}$. The algorithm runs without knowing this index. |

The deterministic cut-cover algorithm samples at consecutive powers of two over the rationals, following the approach of [Koana–Kumabe](https://arxiv.org/html/2609.29141v1). The new proofs below are listed in dependency order.

1. [FoldDet](OCT/FoldDet.lean) and [Fold](OCT/Fold.lean) establish that the window determinants are nonzero and that a matching implies column independence. [FoldMatching](OCT/FoldMatching.lean) derives a rank upper bound from a small blocking set.
2. [FoldSpace](OCT/FoldSpace.lean) expresses the rank difference before and after masking columns as the dimension of a coordinate subspace in a quotient space. [Private](OCT/Private.lean) and [PrivateRank](OCT/PrivateRank.lean) prove that the dimension test on the threefold tensor product retains every essential vertex and bounds the size of the shortlist.
3. [Essential](OCT/Essential.lean) and [EssentialBypass](OCT/EssentialBypass.lean) prove that bypassing a nonessential vertex preserves the minimum cut value for every pair of active terminal sets. The algorithm recomputes the shortlist after each bypass.
4. [TapeRank](OCT/TapeRank.lean), [TapeCubic](OCT/TapeCubic.lean), and [EssentialMachine](OCT/EssentialMachine.lean) implement rank computation, shortlist construction, and the bypass loop. They give a machine-time bound for a single program on all inputs.

The imported SAT theorem has exponent $O(N(\log\log N)^2/\sqrt{\log N})$. The earlier conditional reduction obtains an exponent of $O(k\log\log k/(\log k)^{1/4})$ under a stronger SAT rate. The unconditional theorems use $(\log\log k)^{3/2}$ in the numerator.

## The machine step bound

`Clock.First` requires the machine to be observed halted at step $t$ and running at every earlier step $j<t$. `OracleMachine.step` looks up the current finite control state and the symbols under the tape heads in a fixed transition table. Each tape head moves at most one cell per step. The program's only access to the input comes from the bits initially on its tapes.

| What to check | Lean entry points |
|---|---|
| Fixed program and step counting | [Stack.Exec](OCT/Stack.lean), [Computes.machine](OCT/TapeCompiler.lean), [Poly.simulate](OCT/TapeSimulate.lean) |
| Length bounds under composition and iteration | [TapePoly](OCT/TapePoly.lean), [TapeLoop](OCT/TapeLoop.lean), [TapeWhile](OCT/TapeWhile.lean) |
| Arithmetic, graph preprocessing, and deterministic matrix construction | [TapePolynomial](OCT/TapePolynomial.lean), [TapeNetwork](OCT/TapeNetwork.lean), [TapeLabel](OCT/TapeLabel.lean), [TapeTransfer](OCT/TapeTransfer.lean) |
| Retaining every small subset of the same cut | [TapeSelection](OCT/TapeSelection.lean), [TapeLayers](OCT/TapeLayers.lean), [TapeCatalogue](OCT/TapeCatalogue.lean) |
| Region enumeration, formula construction, time-limited solving, and witness recovery | [TapeValid](OCT/TapeValid.lean), [TapeCNF](OCT/TapeCNF.lean), [TapeSAT](OCT/TapeSAT.lean), [TapeRegionList](OCT/TapeRegionList.lean) |
| Bounded trials and their correctness | [TapeCompress](OCT/TapeCompress.lean), [TapePass](OCT/TapePass.lean) |
| Binary input, uniform scheduling, and first-halt time | [TapeAdaptive](OCT/TapeAdaptive.lean), [TapeRate](OCT/TapeRate.lean), [TapeTheorem](OCT/TapeTheorem.lean), [TapeSize](OCT/TapeSize.lean) |
| Decision at halt, certificate decoding, and the edge-deletion reduction | [TapeDecision](OCT/TapeDecision.lean), [TapeCodec](OCT/TapeCodec.lean), [TapeEdge](OCT/TapeEdge.lean) |

`Stack.Poly` requires a fixed finite stack program with a step bound polynomial in the input bit-string length, with a fixed degree. The compiler turns that program into a fixed transition table. Witnesses in the proof, real-valued rate functions, deadlines, and classical choice add no runtime inputs. Even when an intermediate object has a noncomputable mathematical definition, proving that its encoding satisfies `Poly` still requires an existence proof for a program. The output register stores the most recently emitted bit first. `decision_first` makes that final bit the decision at halt with no extra transitions. [Compiler proof](OCT/TapeCompiler.lean)

For each trial, the machine implementation fixes the parameters and SAT time limit and processes all graph prefixes anew. It selects columns by recomputing minors and may break ties in a different order. It uses truncated arithmetic for budget checks and tautological clauses for SAT padding. The machine is required to produce an equally valid answer, so the time bound can be derived independently of the step-by-step behavior of the earlier `OCT.solve`. Both machine theorems express cost entirely in transition counts, independently of `OCT.work`.

## Section-by-section index to the base reduction

| Manuscript | Theorems and modules to check | Role in the proof |
|---|---|---|
| §2 | [Network](OCT/Network.lean), [Torso.canonical](OCT/Torso.lean), [Closure](OCT/Closure.lean) | A successful choice with the fewest retained vertices gives an interior cut of size exactly $r-1$. The torso preserves all relevant cut values, and solutions can be lifted to the original graph. |
| §3–4 | [Paths.matchable_iff_le_blocker](OCT/Paths.lean), [Isolation.universal](OCT/Isolation.lean), [Matching](OCT/Matching.lean) | Express the number of vertices needed to block paths as a matching criterion. Construct integer labels that work simultaneously for all relevant minors. |
| §5 | [Separation.decay](OCT/Separation.lean), [Transfer.tests](OCT/Transfer.lean), [Transfer.poly_tests](OCT/PolyTransfer.lean) | Detect any subset of the canonical cut even when the reverse input has poles at zero. Integer polynomial numerators give the same tests. |
| §6 | [Selection.pivots_spec](OCT/Selection.lean), [Shadow.layer_spec](OCT/Shadow.lean), [Layers.layer_eq](OCT/Layers.lean) | A combination with regular coefficients cannot replace a column detected in isolation. Iteration retains every small subset of the same cut, and the integer algorithm agrees with the algorithm over the field. |
| §7 | [Dimension](OCT/Dimension.lean), [Regions.build_spec](OCT/Regions.lean), [Peeling.build_spec](OCT/Peeling.lean) | Both cover constructions are proved. The reduction uses the frequency method. |
| §8 | [CNF](OCT/CNF.lean), [Counter](OCT/Counter.lean), [SatSearch](OCT/SatSearch.lean), [Solver.queries_spec](OCT/Solver.lean) | A region is feasible in the original graph exactly when a small formula is satisfiable. The proofs establish bounds on formula width, variable count, and decision calls, and show how to recover a solution. |
| §9 | [Iterative](OCT/Iterative.lean), [Adaptive](OCT/Adaptive.lean), [Qualitative.oct](OCT/Qualitative.lean), [Fixed.oct](OCT/Quantitative.lean) | Perform iterative compression one vertex at a time on general graphs. The quantitative bound allows a direct parameter choice. The qualitative bound works without knowing the SAT convergence rate. |
| §10 | [EdgeTheorem](OCT/EdgeTheorem.lean) | Construct an OCT instance from the original edge set and decode its solution, preserving the budget and the exponent. |

## How the base implementation differs from the manuscript

1. Hall's theorem directly relates blocking sets to matchings, so a separate construction of a family of disjoint paths is unnecessary. Matching isolation uses walk counts over finite fields and doubles the walk length. Integer interpolation uses Lagrange factors without dividing by the denominators and proves the needed divisibility.
2. The multiplicative valuation $v$ represents vanishing order. The condition $v(x)\le1$ means regularity, and $v(x)<1$ means vanishing at zero. Choosing a nonzero pivot with **maximum valuation** is equivalent to choosing a pivot with **minimum vanishing order** in the manuscript. A source-side coordinate of maximum valuation suffices to prove decay of the reverse response.
3. [Scan](OCT/Scan.lean) generates and deduplicates monomials one layer at a time. [Coefficients](OCT/Coefficients.lean) stores a coefficient table for each layer. [Determinant](OCT/Determinant.lean) computes determinants with Bird's division-free algorithm. [Bareiss](OCT/Bareiss.lean) performs elimination using exact division of integer polynomials. Dense coefficient arrays are stored in ascending degree order.
4. The frequency threshold is $B=\lfloor100m^2/b^2\rfloor+1$, which is at most one above the ceiling. The region size satisfies $b|J|\le101m^2$. A columnwise carry circuit for the budget uses at most 23 variables per region or boundary vertex, including the three-state indicator bits and auxiliary bits.
5. [Race](OCT/Race.lean) tries integer budgets $t=1,2,\ldots$ in order and tries the parameter indices $i$. It skips trials whose construction size exceeds the budget. In all other trials, each SAT call takes at most $t$ steps. The algorithm encodes timeouts and definite negative answers separately. Any fixed-degree polynomial in the earliest successful budget preserves the required asymptotic bound. This lets the implementation finish each reduction it starts.

## Work accounting in the earlier implementation

The work function computes costs along the actual sequence of prefixes, budgets, and regions, including unsuccessful trials. Its local charges account for matrix and integer bit lengths, loop iterations, table accesses, and output storage. Some primitive operations and memory accesses use explicit conservative charging formulas. Lean derives the overall bound from those definitions, with no polynomial- or subexponential-time assumption on the reduction itself. [AdaptiveCost.solveWork](OCT/AdaptiveCost.lean)

| Cost | Proof entry points |
|---|---|
| Fixed-width bitwise arithmetic, reads and writes, and sorting | [BitWork](OCT/BitWork.lean), [Trace](OCT/Trace.lean) |
| Matching labels, matrix numerators, and coefficient tables | [IsolationCost](OCT/IsolationCost.lean), [WeightCost](OCT/WeightCost.lean), [CoeffCost](OCT/CoeffCost.lean) |
| Bit length of every numerator and denominator during elimination | [Minors.Reached.bounded](OCT/Minors.lean), [BareissCost](OCT/BareissCost.lean) |
| Candidate lists and region generation, including recomputation | [LayerCost](OCT/LayerCost.lean), [RegionCost](OCT/RegionCost.lean), [BuildCost](OCT/BuildCost.lean) |
| Budget preflight checks, SAT calls, and scheduling | [Preflight](OCT/Preflight.lean), [Fuel](OCT/Fuel.lean), [RegionSearch](OCT/RegionSearch.lean), [IterativeCost](OCT/IterativeCost.lean) |
| External machine execution traces | [OracleCalls.actual_le](OCT/OracleCalls.lean) bounds the sum of actual transitions, halt checks, input encoding lengths, and output decoding budgets by the total work. The sum includes repeated calls and timeouts. |
| Exponent bounds and limits | [Rates](OCT/Rates.lean), [Quasi](OCT/Quasi.lean), [Premises](OCT/Premises.lean) |

The [earlier main theorem](OCT/Main.lean) bounds the work defined by these charging formulas. The newer [machine step theorems](OCT/Result.lean) directly bound the number of steps to halt for a separate implementation. The unconditional theorems use the machine-time proof. The runnable examples use a separate search program that works on small graphs. The [decision agreement theorem](RunAgreement.lean) compares only the answers. Machine code generated by the Lean compiler is outside the scope of the certification.

## Toolchain and licenses

The project pins Lean 4.37.0-rc1 and mathlib revision 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. The LICENSE files were checked at each repository's pinned revision. mathlib, batteries, Qq, aesop, proofwidgets, importGraph, LeanSearchClient, and plausible use Apache-2.0. Cli uses MIT. The newly added cslib-frontier revision 225558fa01522cc77217ded9ca1f576067756409 and cslib revision 5d861be63267a0680e6123f6a0e90a56b4c9fc22 both use Apache-2.0. The dependency list at the pinned revisions otherwise matches the original manifest. The repository excludes dependencies and caches from version control.
