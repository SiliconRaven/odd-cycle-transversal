# Odd Cycle Transversal in subexponential parameterized time from 3-SAT

Research note by SiliconRaven, 6 December 2026. Codex GPT 6.2 Astra completed
the mathematical proof and its Lean 4 formalization. Antigravity Gemini 4 Neon
wrote the [paper](paper.pdf). See the [contribution statement](README.md#author-and-ai-contributions).

The [closed Lean theorems](OCT/Unconditional.lean)
bound first-halt times on a finite multitape model. Sections 1–10 explain
the reduction, with the [conditional bounds](OCT/Result.lean) distinguished
from the unconditional result in §11. See [the proof index](FORMALIZATION.md)
for the differences between implementations. This work has not had peer review.

## 1. Result

Let $G$ be a finite undirected simple graph. Odd Cycle Transversal (OCT)
asks for at most $k$ vertices whose removal leaves a bipartite graph.

**Unconditional result.** Vertex OCT and Edge Bipartization each admit a
fixed deterministic multitape search and decision algorithm running in

$$
(n+2)^{O(1)}\,2^{O(k(\log\log k)^{3/2}/(\log k)^{1/4})}
$$

for large $k$, on $n$-vertex graphs and binary budgets. In particular
the exponent is $o(k)$. Section 11 supplies both algorithms required by
the reduction. The sharper bound below is conditional.

**Transfer theorem.** Suppose there is a uniform deterministic algorithm for 3-SAT
on $N$ variables in time $2^{o(N)}|F|^{O(1)}$, where $|F|$ is the formula
length. Then there is a uniform deterministic algorithm that finds an OCT of
size at most $k$, or reports that none exists, in $2^{o(k)}|I|^{O(1)}$
bit operations, where $|I|$ is the length of the graph instance.

More explicitly, a SAT exponent of
$O(N\log\log N/\sqrt{\log N})$ gives an OCT exponent of
$O(k\log\log k/(\log k)^{1/4})$, for sufficiently large $k$.
This addresses the general-graph OCT question of [Kundu et al., §13](https://arxiv.org/html/2612.03668v1#S13).
No counting oracle is needed. The SAT algorithm is an explicit premise.
In particular, taking either of the announced fixed-width counting
algorithms of [OpenAI](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026)
or [Anthropic](https://hexagonmath.org/pdf/2610.00577) as a theorem
supplies the qualitative premise by testing whether the count is positive.

We use the deterministic cut-covering theorem of
[Koana and Kumabe, Theorem 1.2](https://arxiv.org/html/2609.29141v1)
and bipartite matching isolation as in
[Fenner, Gurjar and Thierauf](https://arxiv.org/abs/1601.06319) and
[the MFCS 2025 representation construction, §3](https://doi.org/10.4230/LIPIcs.MFCS.2025.54).
Section 4 includes the isolation argument. We also use the vertex form of
Menger's theorem, including unit capacity on endpoints.

The main reduction takes an OCT of size $m=k+1$ and an integer $1\le b\le m$.
It produces at most $2^{O(b\log(2m/b))}$ 3-SAT instances, each with
$O(m^2/b)$ variables. The work, excluding SAT calls, is at most

$$2^{O(\log^2(m+2)+b\log(2m/b))}|I|^{O(1)}.$$

The size tradeoff comes from covering a minimum separator by small sets.
The construction uses **all small subsets of the same separator**. Merely
retaining some minimum cut separately for each vertex would not suffice.

## 2. Compression and a network with deletable endpoints

If $k\ge |V(G)|$, return all vertices. Handle $k=0$ by bipartiteness testing.
Add vertices one at a time, always maintaining a solution of size at most
$k$ on the processed graph. Adjoin the new vertex to the deletion set. If
its size is now $k+1$, call it $W$ and solve the compression problem below.
Failure implies failure for the full graph by restriction to the prefix.
From now on $G$ denotes the current prefix, $H=G-W$, and $h$ is a fixed
proper Boolean coloring of $H$.

Imagine retaining a subset $K$ of $W$, with a proper coloring $c$ on
$G[K]$. Write $r=|K|$. Deleting $W\setminus K$ leaves budget $r-1$.
In particular $K$ must be nonempty. On the surviving part of $H$ any
proper coloring has the form $h(v)\oplus f(v)$, with the bit $f$ constant
on each surviving connected component.

Make one directed network with interior $H$ (replace its edges by both arcs).
Create disjoint universes of $2m$ source ports $s_{w,i}$ and $2m$ sink ports
$t_{w,i}$ for $w\in W$, $i\in\{0,1\}$. Add an arc from $s_{w,i}$ to each
$H$-neighbor of $w$ with base color $i$, and an arc from each such neighbor
to $t_{w,i}$. Sources have no incoming arcs and sinks have no outgoing arcs.
For the imagined choice, the active sets are

$$P=\{s_{w,c(w)}:w\in K\},\qquad Q=\{t_{w,1-c(w)}:w\in K\}.$$

Neighbors of active sources require $f=1$. Those of active sinks require
$f=0$. Thus an interior deletion set works exactly when it separates $P$
from $Q$. A component with neither demand can use either flip bit.

**Allow ports themselves to be deleted**, at unit cost per port. Existence
of some proper choice with a cut of size at most $r-1$ is still equivalent
to compressibility. Indeed, for each terminal $w$ whose active source or
sink was cut, delete $w$ instead. This costs at most the number of cut ports
and removes both of its demands. The other direction uses the interior cut
given by a solution. This observation is about existence over all choices.
The optimum for an individual fixed choice can change.

In a yes-instance take a successful choice with $r$ smallest possible.
Its minimum cut size is exactly $r-1$. A cut of size at most $r-2$ would
allow us to drop any one retained vertex. Moreover **every minimum cut is
interior**. An inactive port cannot help, and dropping a retained vertex
whose port was cut would leave a successful choice with fewer retained
vertices. When $r=1$ the cut is empty. These choices are for the proof
only. The algorithm never enumerates $K,c$.

Apply the cut-covering theorem once, with the full port universes as the
two terminal sets. It deterministically finds in polynomial time a set $Z$
of size $O(m^3)$ containing the ports and some minimum cut for every pair
of active subsets. Replace the network by its directed torso on $Z$.
There is an arc $u\to v$ for distinct $u,v\in Z$ if there is a path between
them whose internal vertices avoid $Z$. For any deleted subset of $Z$,
reachability between remaining vertices of $Z$ is unchanged, by compressing
paths or expanding arcs to walks. Consequently all active minimum cut values
are unchanged. The same minimal successful choice still has only interior
minimum cuts. The torso has source-only and sink-only ports and a bidirected
interior $U=Z\cap V(H)$. It may contain direct port-to-port arcs. None run
from $P$ to $Q$ for the successful choice, since it has an interior cut.
The final SAT instance uses the original graph, not the torso.

## 3. A canonical separator and its extra paths

In the torso choose, among minimum $P$–$Q$ separators, one $X$ minimizing
the number of vertices reachable from $P$ after deletion of the separator.
Write $R$ for the reachable interior vertices after deleting $X$. In
particular there is no interior edge from $R$ to $U\setminus(R\cup X)$.

For the forward auxiliary graph discard sink ports. Give every $v\in U$ a
new sink-only copy $v^*$ with the same predecessors as $v$ (including any
source ports). No copy has an outgoing arc. For the reverse auxiliary graph
discard source ports and reverse the remaining arcs, without adding copies.

Say a set of targets is linkable from a port set if vertex-disjoint paths
from distinct ports can reach all the targets. In both graphs $X$ is
linkable from the respective active ports. Indeed take $|X|$ disjoint
$P$–$Q$ paths by Menger's theorem. Each meets $X$ once and they exhaust $X$.

**Extra path lemma.** In the forward graph $X\cup\{x^*\}$ is linkable
from $P$ for every $x\in X$, individually.

Suppose not. By Menger there is a blocker $Y$ of size at most $|X|$ for
paths from $P$ to these targets. Since $X$ alone is linkable and copies
cannot help block paths to $X$, $Y$ has size $|X|$ and contains no copy.
It blocks all paths to $X$, hence also all $P$–$Q$ paths in the torso.
It is therefore an interior minimum cut. The reachable set after deleting
$Y$ is contained in the one after deleting $X$, because no path surviving
$Y$ from $P$ can touch $X$. The inclusion is strict. On the disjoint path
to $x$, its predecessor is reachable after deleting $X$, and has an arc
to $x^*$. It cannot be reachable after deleting $Y$. This contradicts
the choice of $X$.

Conversely, for $v\in U\setminus(R\cup X)$, $X\cup\{v^*\}$ is not
linkable from $P$. Every path to $v^*$ must already meet $X$, since
otherwise replacing its final step by a step to $v$ would reach $v$.

## 4. Deterministic path matrices

We detail bit complexity because enumerating assignments of arc weights
or working with expanded multivariate determinants could destroy the time
bound. Let $L\ge 2$ bound all row and column counts below, with
$L=O((m+1)^3)$. We use integer entries of $L^{O(\log L)}$ bits computed
in $L^{O(\log L)}$ bit operations.

**Matrix labeling lemma.** For a prescribed rectangular pattern of allowed
entries there is a deterministic labeling by integers such that every
square submatrix has nonzero determinant exactly when its pattern has a
perfect matching. No condition on the signs of the final labels is needed.

Here are details. On the complete bipartite $L$ by $L$ index set, a list
of $L^{O(\log L)}$ nonnegative weight functions with maximum weight
$L^{O(\log L)}$ suffices to isolate a unique minimum perfect matching in
any matchable subgraph, for at least one list member. Smaller square
patterns can be padded with forced disjoint edges. To see the list bound,
start with the union of optimal matchings (initially all perfect matchings),
of girth greater than $\ell=2$. There are $O(L^4)$ simple cycles of length
at most $2\ell$ in this support. Mark four successive endpoints dividing
such a cycle into segments of length at most $\ell/2$ (allow repeats).
Each short segment is determined by its endpoints since two distinct such
paths would give a cycle of length at most $\ell$.

Index the edges by distinct integers $0,\ldots,L^2-1$. The alternating
sum of their powers $2^{\mathrm{index}}$ around any simple cycle is nonzero
by dominance of its largest term. The product of the absolute sums over
the short cycles has $O(L^6)$ bits. One of the first $O(L^6)+1$ primes
therefore divides none of them (one may use $100(L+1)^6$ primes).
Refine the current lexicographic weights by the residues of the powers
modulo this prime. No short cycle remains in the new optimal support.
Indeed any cycle in that support must have zero alternating weight vector.
Take one optimal matching per cycle edge containing that edge, and add
these matchings as a regular bipartite multigraph. Adding and subtracting
one along alternate cycle edges in either direction keeps it nonnegative
and regular. By Hall's theorem it decomposes into perfect matchings. A
nonzero alternating weight would lower the total in one direction, an
impossibility. The new support is a subgraph of the old one.

Double $\ell$ each round, until the support has no cycle. There is then
only one optimum. Enumerate all prime sequences for these $O(\log L)$
rounds, packing lexicographic weights in a radix larger than $L$ times the
largest prime. By the usual polynomial bound on the first $s$ primes, both
the construction time and the magnitude of the packed weights satisfy
the claimed quasipolynomial bounds.

For list member $j$, put $2^{w_j(e)}$ at each allowed position $e$.
A uniquely minimum matching makes the determinant nonzero
by its uniquely smallest power of two. Interpolate each entry at consecutive
integer grid points $j$ by a polynomial in $t$. Multiply the entire matrix
by the factorial of the list length to clear denominators. Degrees and
coefficient bit lengths are quasipolynomial by the Lagrange formula.
Every matchable minor is now a nonzero polynomial, since some grid point
works for it. With $M$ the maximum of 1 and the entry coefficient $\ell_1$
norms, substitute $t=2+L!M^L$. The coefficient norm of any minor is at
most $L!M^L$, so its leading nonzero term dominates all lower terms.
The resulting integers still have quasipolynomial bit length. This proves
the lemma without listing the minors.

In either auxiliary graph use the non-port vertices as rows. Form the
pattern $[D-A\mid B]$, where $D$ is diagonal, $A_{vu}$ is allowed for
an internal arc $u\to v$ and $B_{vp}$ for an arc from port $p$ to $v$.
Use the lemma to label this pattern, taking $A_{vu}$ to be the negative
of the off-diagonal label. Entries into copies are labeled
independently of entries into their originals. Set

$$ T(z)=(D-zA)^{-1}B. $$

Here $z$ is a fresh variable. The inverse exists at $z=1$ by the diagonal
matching and at $z=0$ since every diagonal entry is nonzero. For equally
many targets $J$ and ports $P'$ the minor of $T(1)$ on $J,P'$ equals,
up to sign, the determinant obtained by replacing columns $J$ of $D-A$
by $B[:,P']$, divided by $\det(D-A)$. This follows by left multiplying
the replacement matrix by $(D-A)^{-1}$.

A matching in the replacement pattern chooses one predecessor for each
non-port vertex, one successor for each chosen port and each non-target
internal vertex, and none for targets. It decomposes into disjoint paths
from the chosen ports to the targets and cycles, including diagonal loops.
Conversely a linkage can be completed with diagonal entries. Hence the
target rows restricted to active ports are independent exactly when the
targets are linkable. Independence at $z=1$ also implies independence
over the rational function field $\mathbb Q(z)$.

## 5. Isolating subsets of the same cut

Let $a_v$ be the row of the forward $T(1)$ for the **copy** of $v$,
and $b_v$ the row of the reverse $T(z)$ for the **original** $v$.
Each row has $2m$ coordinates. These rows are constructed for the full
port universes without knowing $P,Q,X$.

Write $\nu(u)$ for the order at zero of a rational function, with
$\nu(0)=+\infty$. A function is regular at zero when $\nu\ge0$.
The following separation property is the reason a single selected cut
can be covered even in the presence of ties.

**Separation lemma.** For any $Y\subseteq X$ there exist column vectors
$p\in\mathbb Q^{2m}$, $q\in\mathbb Q(z)^{2m}$ such that, for
$u_v=(a_v p)(b_v q)$,

$$\nu(u_v)=0\quad(v\in Y),\qquad \nu(u_v)>0\quad(v\in U\setminus Y).$$

Choose $p$ supported on $P$, annihilating all **original** forward rows
for $X$. By the extra path lemma each copy row for $X$ is individually
outside the span of those original rows on $P$. Since $|P|=|X|+1$,
the annihilator on $P$ is one-dimensional, and any nonzero $p$ in it
is nonzero on every copy row for $X$. All copy rows
for $U\setminus(R\cup X)$ are in the original span by nonlinkability and
independence of $X$. Their dot products with $p$ are zero.

Reverse rows for $X$ are independent on $Q$. Choose $q$ supported on $Q$
so that $y=T(z)q$ equals 1 on $Y$ and 0 on $X\setminus Y$. The entries
of $q$ may have poles at zero. Nevertheless, on $R$ the reverse system
satisfies

$$(D_{RR}-zA_{RR})y_R=z A_{RX} y_X.$$

Indeed there is no arc from an active reverse port into $R$, since
that would give a surviving $P$–$Q$ path. In the reverse graph any
incoming interior arc to $R$ from outside $R$ must come from $X$.
The displayed matrix has an inverse regular at zero, since its constant
term is invertible. Thus $y_R$ vanishes at zero. Elsewhere outside $X$
the first factor is identically zero, even if the second has a pole.
This proves the lemma. The two vectors are witnesses in the analysis
and are never computed by the algorithm.

## 6. Listing small subsets without enumerating all of them

For a $j$-subset $J\subseteq U$ form a column $C_J$ of coefficients of

$$\prod_{v\in J}(a_v p)(b_v q),$$

now treating **all** coordinates of $p,q$ as formal indeterminates.
Its dimension is

$$d_j=\binom{2m+j-1}{j}^2\le (9m/j)^{2j}\qquad (1\le j\le m).$$

The coefficients are rational functions of $z$. For each $j$-subset
$Y$ of $X$, evaluation at its vectors from §5 is a linear functional
with value of order zero on $C_Y$ and strictly positive order on all
other $C_J$ at that level. Every other $J$ contains a vertex outside $Y$.

**Column selection.** For a finite list of columns, keep at most the row
count of original columns so that each input column is a linear combination
of kept columns with coefficients regular at zero. Use Gaussian elimination.
In the remaining rectangle choose a nonzero pivot of smallest order among
all its entries. Subtract multiples of the pivot column from the other
columns to zero the pivot row. Each multiplier is regular, since it is an
entry divided by the pivot. Recurse with that row and column removed,
stopping on a zero rectangle. Substituting the residual expressions back
proves the assertion for the original pivot columns, since sums and
products of regular coefficients are regular.

If $Y\subseteq X$ is in the input, its column **must be kept**. Otherwise
the linear functional above gives a sum of terms of strictly positive
order for a value of order zero. This argument needs the regularity of
the coefficients. Ordinary arbitrary basis selection need not work.

Start $\mathcal F_0=\{\varnothing\}$. For $j=1,\ldots,b$, extend every
member of $\mathcal F_{j-1}$ by each vertex not in it. Deduplicate the
resulting sets, perform column selection and let $\mathcal F_j$ consist
of the retained labels. By induction **every** $j$-subset of $X$ is
generated and kept, simultaneously for the same $X$. Each level has at
most $d_j$ labels and only $|U|d_{j-1}$ candidates ($d_0=1$).

For clarity, all this fits the claimed **bit** bound. Replace each
transfer by its adjugate times $B$, scaling every column at a given
level by the same nonzero factor, a unit at zero. Now all entries are
integer polynomials of degree $O(jL)$. Cofactor expansion bounds their
coefficient bit lengths by $L^{O(\log L)}$ (including the product of
$j\le m$ factors and sums of at most $(4m^2(O(L)+1))^j$ terms).
Compute them by polynomial matrix operations and ordinary multiplication
tracking the two multidegrees, with at most $d_j$ coefficient slots at
any stage. For pivot elimination use reduced rational functions or
fraction-free elimination. An entry of a residual Schur complement
is a bordered minor divided by the common previous pivot-block determinant,
by the block determinant identity. Numerator and denominator degrees are
$O(d_j jL)$, and coefficient bit lengths are polynomial in $d_j$ and
$L^{O(\log L)}$ by the determinant expansion. One can recompute these
minors by evaluation/interpolation on consecutive integers, avoiding
any assumption of unit-cost rational operations. One may compare orders
on the numerators alone because the denominator is common. The number
of operations is polynomial in $d_b$ and $L^{O(\log L)}$. No polynomial
in the indeterminates used in §4 is expanded across distinct arc labels.

## 7. Covering a whole separator

For a related covering argument on downward-closed families, see
[Koana, Kumabe and Nederlof, Lemma 3.1](https://arxiv.org/html/2612.05927v1#S3).

First output all sets on levels $0,\ldots,b-1$. This covers $X$ whenever
$|X|<b$. Otherwise let $\mathcal F=\mathcal F_b$ and
$B=\lceil100m^2/b^2\rceil$. For any subset $J$ of a member of $\mathcal F$
define $w(J)$ to be the number of members containing $J$. Output the region

$$C(J)=\{v\in U:B\, w(J\cup\{v\})\ge w(J)\}.$$

Its size is at most $Bb$, since $\sum_{v\in U}w(J\cup\{v\})=b\,w(J)$
and $w(J)>0$. At most $2^b d_b$ regions are generated this way. Enumerate
subsets of the listed members, never all $b$-subsets of $U$.

For coverage start at $J=\varnothing$. If $C(J)$ misses some $v\in X$,
adjoin $v$ to $J$. Each step reduces $w$ by a factor strictly greater
than $B$. This cannot happen $b$ times since $w(\varnothing)\le d_b<B^b$
and every subset of $X$ of size at most $b$ extends to a listed $b$-subset
of $X$. Thus some enumerated $C(J)$ contains $X$. The output regions have
size $O(m^2/b)$ and their number is $2^{O(b\log(2m/b))}$.

### Alternative using one-element extensions

Small subsets can be turned into small vertex sets containing an entire
separator. Here is a combinatorial algorithm using only the lists in §6.
Set $D=\lceil 100m^2/b\rceil$. For a remaining set $J$ at a level $j<b$ let

$$E(J)=\{v\notin J:J\cup\{v\}\text{ remains at level }j+1\}.$$

While the empty set remains, choose any remaining $J$ of size less than
$b$ with $|E(J)|\le D$. Output $J\cup E(J)$ as a candidate deletion
region. Erase $J$ and all its supersets from the lists.

A choice always exists. Otherwise, starting at the empty set there are
more than $D^b$ chains of successive extensions up to level $b$. At most
$b!$ chains end in any one set. This contradicts

$$D^b/b!\ \ge (100m^2/b^2)^b > (9m/b)^{2b}\ge d_b.$$

Each step removes a set. Consider the first step whose chosen $J$ is
contained in $X$. It exists since eventually the empty set is chosen.
No previous step erased a subset of $X$. For every $v\in X\setminus J$,
$J\cup\{v\}$ was generated and remains, so this step covers all of $X$.
This also works for $|X|<b$ or $X=\varnothing$. The sizes of the output
regions are at most $b+D=O(m^2/b)$, their number at most
$\sum_{j=0}^{b-1}d_j=2^{O(b\log(2m/b))}$. Even scanning the lists
afresh at every step fits the time bound.

## 8. Small 3-SAT instances

For each output region $J$ use the **original** prefix graph and allow
deletions only in $T=W\cup J$. At least one such region suffices whenever
the prefix is compressible. Indeed the torso cut $X$ lifts to an interior
cut of the original network, and $(W\setminus K)\cup X$ works.

For each vertex of $T$ create Boolean indicators for its three possible
states (deleted, red, blue). Enforce exactly one with one three-literal
and three two-literal clauses. For an edge inside $T$ forbid each pair
of equal retained colors by a two-literal clause.

Outside $T$ the graph is bipartite with known base coloring $h$. For
each connected component there, compare all pairs of incident edges
$uv,wz$ with $u,w\in T$ and $v,z$ in the component, including $u=w$.
When both endpoints in $T$ are retained, require

$$c(u)\oplus c(w)=h(v)\oplus h(z).$$

Each forbidden color pair is a two-literal clause. These constraints are
necessary and sufficient. The retained incidences of one component must
all prescribe the same flip $1\oplus c(u)\oplus h(v)$. If there are no
such incidences the flip is arbitrary. There is no variable per component.

Finally enforce at most $k$ deleted indicators. Pad to a power of two and
sum them on a balanced binary tree with ripple-carry adders. Level $i$
uses $O(i|T|/2^i)$ bounded-fan-in Boolean gates, hence $O(|T|)$ in all.
Use a binary comparator and standard gate equivalences for fan-in at
most two, with at most three literals per clause. Total variables are
$O(|T|)$ and length is polynomial in the input. A satisfying assignment
recovers an actual deletion set. With a decision solver, fix variables
one at a time with unit clauses at polynomial additional cost.

No negative answer relies on testing all guesses of terminal colors.
The separation and covering lemmas ensure a yes-instance has a successful
formula. Every positive answer is sound by the original-graph encoding.

## 9. Running time and uniformity

There are at most $|V(G)|$ compression steps. For the quantitative
premise take $b=\lceil m/(\log_2 m)^{1/4}\rceil$ at large $m$, with
rounding within a constant factor sufficient. The list construction
exponent is $O(\log^2 m + b\log(2m/b)) =
O(m\log\log m/(\log m)^{1/4})$. The SAT variable count is
$O(m(\log m)^{1/4})$. If necessary pad to this scale with fresh variables
fixed by unit clauses.
The SAT exponent and the logarithm of the number of calls are both
$O(m\log\log m/(\log m)^{1/4})$. Polynomial factors and the linear
number of prefixes do not change the claimed bound.

For the qualitative premise alone, run the compression algorithms with
$b=\lceil m/2^i\rceil$ for $0\le i\le\lceil\log_2 m\rceil$ by
round-robin simulation, stopping as soon as any one finishes. They are
all correct. For each fixed $i$, the SAT variable count is $O(2^i m)$,
so the solver contributes $2^{o(m)}$ for that $i$. The limsup of the
remaining exponent divided by $m$ is at most $C(i+1)/2^i$ for a common
constant $C$, after factoring out a common polynomial in the input size.
Let $i$ grow after taking the limsup. The round-robin overhead is polynomial
(even fixed polynomial slowdown preserves the limit). This gives a single
algorithm and needs no computable convergence rate for the SAT bound.

### A uniform implementation with timeouts

Here we detail the bit-complexity argument for the first restart algorithm
used in the Lean formalization. This also explains why a polynomial
overhead for tape storage, address arithmetic or restarting a computation
does not affect either exponent. The internal work charge and its bound
are formalized. The following analysis applies to this implementation.
The machine-time proof below it uses a different bounded trial.

Number the vertices, store edges as bits, and let $I\ge 1$ bound the
input length. Within each compression step, compute the torso vertex set
once using the cited cut-cover algorithm. Fix a constant $c$ large enough
that the number of rows and columns needed for either labeling is at most
$c(k+1)^3$. For an index $i\le\lfloor\log_2 m\rfloor$ use
$b=\lceil m/2^i\rceil$ and pad the SAT calls to $N=2346m2^i$ variables.
The constant follows from $b|J|\le 101m^2$ and a linear counter with 20
auxiliary variables per ternary state, in addition to its 3 indicators.

Let $u=\lceil\log_2(c+2)\rceil+3\lceil\log_2(k+2)\rceil$ and
$M=2+c(k+1)^3+2^{13u(u+1)}$. This bounds the order of the two labeling
grids and the size and maximum weight of the isolating family in the
formalized variant. The variant hashes signed walk counts over a prime
field, refining the weight once per doubling of the walk length. The
bounds are in [Isolation.lean](OCT/Isolation.lean).

For each prefix let $n_0$ denote its vertex count. At fuel $t=1,2,\ldots$
try the indices in increasing order. Test the guard

$$q_i=n_0+k+2^b+d_b+M+2\ \le\ t.$$

On failure skip the index. On success run the corresponding reduction,
allowing each SAT query at most $t$ machine steps. A timed-out query
invalidates the trial. Stop at the first completed decision, with a
witness if affirmative. Even when the guard fails, its computation is
cheap. At a compression step $k<n_0$. Evaluate the binomial coefficient
by factorials and exact division on $O(m\log(m+2))$-bit integers.
The binary powers used in $M$ have $O_c(\log^2(k+2))$ bits. No lists
of monomials or weights are generated before the guard.

For a successful guard set $P=I+t+c+4$. The following bounds give a
direct polynomial simulation of the trial. All powers in these polynomial
bounds have fixed exponents, independent of $i$, $b$, and the prefix.

* Closure can use $O(I^3)$ Boolean operations on two flat reachability
  tables. In the labeling routine both grid order and the count and
  magnitude of isolating weights are at most $P$. The prime search
  and the packed-weight computation use polynomially many operations
  in these bounds. Forming powers of two, Lagrange products and their
  sums uses integers of polynomially many bits, including intermediate
  products. The transfer numerators are polynomial determinants. Bird's
  recurrence stores one matrix per stage and uses $O(L^4)$ polynomial
  operations for an order-$L$ determinant. Each stage adds one factor
  from the original matrix and sums polynomially many terms, so degrees
  and coefficient bit lengths grow by at most a polynomial per stage.
* At any level $j\le b$, $d_j\le d_b\le P$. Generate the two lists of
  monomials by adding one index to a previously deduplicated multiset
  and deduplicating again. Each one-sided list has size at most $d_j$.
  There are at most $|U|d_{j-1}$ candidate columns, and computing
  each entry by rebuilding the whole coefficient table still costs only
  a polynomial in $P$. Store the previous table before starting the
  next degree. The degree/height bounds in §6 apply. Each pivot round
  scans and updates at most the full rectangle. Bareiss products,
  differences, and division by the previous minor use polynomials of
  polynomial degree and bit length. For exact division, recover the
  quotient coefficients from low to high using the lowest nonzero
  denominator coefficient. The quotient is itself a bounded minor.
  Each intermediate dividend is a coefficient minus a partial convolution
  of two bounded polynomials, so its bit length is polynomial as well.
  Store the updated rectangle before beginning the next round.
* The number of probes, including duplicates, is at most $2^b d_b$.
  Each probe may scan all vertices and all listed members. For each
  region the connectivity, color tests, and counter construction use
  only polynomially many finite scans. There are $O(N^2)$ clauses and
  at most $N+1$ distinct search stages per region. Replaying the visited
  queries to check for timeouts is a constant number of passes. Each
  call requires polynomial input length and at most $t$ transitions.
  Here $N\le2346m^2$. Store the coloring as a fresh table when
  advancing to the next prefix.

These bounds cover both the number of operations and every operand size.
For a tape implementation use schoolbook arithmetic, a sequential file
of records for each intermediate table and a scan for any indexed
access. The total number of records written in a trial is polynomial in
$P$ since each operation writes at most polynomially many records.
Their widths, scan counters and loop indices also have polynomially many
bits. Even copying a whole table per lookup therefore incurs at most
polynomial overhead. The number of nested algorithmic phases is fixed,
and all recurrences of growing depth use materialized previous stages.
This gives $P^{O(1)}$ bit operations per trial, including unsuccessful
ones. It does not require the cost of any particular compiler or runtime
to match the formal charges exactly.

For any index $i$ the search has finished by fuel
$T_i=\max(1,q_i,\mathrm{SATcap}(N))$, where the cap bounds the time of
an $N$-variable call of the stated polynomial length. The algorithm
does not compute the SAT cap. By that fuel there are at most
$T_i(1+\lfloor\log_2 m\rfloor)$ trials. Over all prefixes, bound $n_0$
by $I$ in $q_i$. The resulting total is polynomial in $I+T_i$ for
**every** scheduled $i$. Minimizing this bound gives the qualitative
argument above, and an index with $2^i=\Theta((\log m)^{1/4})$ gives
the quantitative one. A fixed polynomial only multiplies the exponent
by a constant and changes the fixed polynomial degree in $I$.

### First-halt bound in Lean

[The machine-time proof](OCT/TapeTheorem.lean) establishes the same
asymptotic bounds directly for a finite multitape program. A primitive
stack program can push or pop one bit, branch on a top symbol, sequence
commands and loop while a stack is nonempty. The
[compiler](OCT/TapeCompiler.lean) implements a whole fixed program by
finite transition tables. Its step proof includes draining the output.
An assertion of polynomial computability supplies one such program and
one degree before quantifying over string inputs. Every use of bounded
iteration includes a proof that intermediate strings have polynomial
length. This prevents charging arbitrary function evaluation as one step.

A trial fixes the fuel and the parameter index for the entire sequence
of graph prefixes. It guards matrix construction using the full vertex
count and a capped size test. The encoded trial input includes unary fuel,
so polynomial time here is polynomial in the fuel value. Everything from
constructing the network to recovering the original coloring has a
polynomial stack-program realization on guarded inputs. For column
selection we recompute the bordered minors described in §6 with the
division-free determinant routine and compare trailing degrees. The
common denominator does not affect the ordering. The proof allows a
different order for resolving ties. SAT padding uses tautologies so
that every variable occurs and every original assignment is preserved.

The outer search restarts complete trials, generating the unary fuel
itself. It enumerates all scheduled indices at each fuel. By the deadline
for any one index, the total number of trials and all their input lengths
are bounded by fixed polynomials in $I+T_i+2$. The proof supplies **one**
machine that works for every graph and binary budget. It first halts
with the correct Boolean decision and a decodable certificate within the
claimed step bound. It has no access to the deadline, the rate function,
or the witness used to prove coverage. The external SAT and cut-cover
programs are fixed in advance and simulated by finite instructions.
The final theorem absorbs the binary budget header into the parameter
exponent, giving the bound $(n+2)^d 2^{g(k)}$.

## 10. Corollary and scope

Under the same premises, **Edge Bipartization** has the same bounds.
Return all edges if $k\ge |E|$. Otherwise replace each original vertex
by $k+1$ independent copies. Replace each edge $uv$ by two private
vertices $a_e,b_e$ joined to each other, with $a_e$ adjacent to all
copies of $u$ and $b_e$ to all copies of $v$. This graph has polynomial
size. From a valid edge deletion, duplicate the coloring on each bundle,
delete $a_e$ for each deleted edge, and extend the coloring to the
remaining private vertices. Conversely at most $k$ vertex deletions
leave a surviving copy of each original vertex. Pick one per bundle.
Each edge with both private vertices surviving imposes opposite colors
on the chosen copies via a path of length three. Drop edges with
a missing private vertex, at most $k$ of them.

The proof concerns unrestricted vertex OCT on general graphs. It does
not impose independence on deleted vertices, and choosing a canonical
minimum cut need not preserve such a restriction. It proves an asymptotic
reduction, with potentially enormous constants and intermediate matrices.
Practical performance and priority are separate questions.

## 11. Discharging the two algorithmic premises

The parameters of the [transfer theorem](OCT/Result.lean) are a uniform
cut-cover machine, a uniform SAT machine, and proved bounds. Here we
derive them. Neither [closed theorem](OCT/Unconditional.lean) takes
parameters. The machines and the polynomial degrees precede the input
quantifiers.

### 11.1. Deterministic cut covering

We adapt [Koana and Kumabe, §§3–6](https://arxiv.org/html/2609.29141v1)
using geometric evaluation over the rationals. All rank tests use integer
matrices. Here $n$ is the order of the directed input and $S,T$ are the
two disjoint terminal sets. Put $p=|S|+|T|$. A nonterminal is essential
if some active subsets $A\subseteq S,B\subseteq T$ force it into every
minimum $A$–$B$ cut. Endpoints may be cut.

It suffices to list at most $2p^3$ vertices including every essential
nonterminal. If a live nonterminal is missing from the list, bypass it.
Join all its incoming neighbors to all its outgoing neighbors and
isolate the bypassed vertex. For any deletion set avoiding that vertex,
paths between other vertices are preserved by shortcutting or expanding
walks. For each active pair some optimum avoided the vertex. All optimum
values therefore survive. **Recompute** the list before the next bypass.
Within $n$ bypasses there are at most $2p^3$ live nonterminals.
Including the terminals gives at most $3p^3$ vertices, also for $p=0$.
Some minimum cut for every active pair is supported there, by lifting
from the final graph. See [EssentialBypass](OCT/EssentialBypass.lean).

#### Folded matching matrices

Use a support pattern with at most $N$ rows and at most $N$ columns,
each separately indexed by distinct positions in $0,\ldots,N-1$.
Each column is expanded to $t$ columns and each row to $\ell=t+2N$
rows. Put $K=N(t+N)+1$ and $D=K+t-1$. Column $v$ gets an interval
$I_v$ of $K$ consecutive indices starting at $vK$. Row $w$ gets
$\ell$ consecutive indices starting at $NK+w\ell$. In allowed blocks
the entry for row index $j$ and column offset $0\le a<t$ is

$$ 2^{ja}\prod_{i\in I_v}(2^j-2^i). $$

All other entries are zero. Any matchable family of columns has
linearly independent expanded columns. To see this, a nontrivial
dependence would give $s\ge1$ nonzero polynomials $g_v$ of degree at
most $D$, each the corresponding column root-product times a polynomial
of degree less than $t$. Their span has dimension $r\le s\le N$.

For an independent basis $h_1,\ldots,h_r$ of this span, the polynomial
$\det[h_i(2^a X)]_{0\le a<r,\,1\le i\le r}$ is nonzero, of degree
at most $rD$. For nonvanishing, induct on $r$. At all sufficiently
late geometric samples the first $r-1$ rows on the first $r-1$
polynomials are independent by induction. If the determinant were
identically zero, a nontrivial combination vanishing on one late
window of $r$ samples would vanish on every subsequent sample. Indeed
at each shift the last row is in the span of the first $r-1$.
Infinitely many roots contradict independence.

Whenever a nonzero member of the span vanishes on an entire interval
of length $h\ge N$, the determinant vanishes at at least $h-N$
distinct window starts there. The column intervals give
$s(K-N)\le rD$, forcing $r=s$ since $D>s(t+N-1)$.
In each of $s$ matched row intervals the sum of the incident $g_v$
vanishes by the dependence. This sum is a nonempty combination of
independent polynomials, hence nonzero. Now
$s(K+\ell-2N)\le sD$, impossible since $K+\ell-2N=D+1$.
See [Fold](OCT/Fold.lean). For an upper bound, if $h$ original rows
cannot be covered by a matching, a cover by at most $h-1$ rows and
columns bounds the expanded rank by $(h-1)\ell$.

#### Detecting essential vertices

In each direction use $U$ consisting of the $n$ originals and their
$n$ sink-only copies, with $n$ extra source ports. The pattern of
§4 has $h=2n$ rows and $N=3n$ columns. Each port leads to its
original and copy. Inactive ports can be suppressed by adding their
coordinate blocks to the row span. For an active port set $A$ and
targets $X\subseteq U$, write $L(X,A)$ for the row span enlarged
by the coordinate blocks of $X$ and all ports outside $A$. Let
$r(X,A)$ be the rank of the folded matrix with those columns zeroed.
Projection onto the other coordinates gives

$$\dim L(X,A)=t(|X|+n-|A|)+r(X,A).$$

Write $\Delta(L,C)=\dim(L+C)-\dim L$. Adding the coordinate
block $C_y$ of $y\notin X$ gains $t+r(X+y,A)-r(X,A)$ dimensions.
Here $X+y$ means $X\cup\{y\}$. If $X+y$ is linkable, the new
cleared pattern has a matching covering the rows. The gain is at
least $t-e$, where $e=h(\ell-t)=2hN$. If $X$ is linkable and
$X+y$ has a blocker smaller than $|X+y|$, the gain is at most $e$.
The [rank bound](OCT/FoldMatching.lean) uses nonreachable undeleted
rows and their possible predecessors to obtain the needed small
row/column cover. The full ambient space modulo $L(\varnothing,S)$
has dimension at most $|S|t$, by diagonal matching.

Take $t=16(n+1)(e+1)$. Use three such quotient spaces as tensor
factors, forward from $S$, backward from $T$, and forward from $S$
again. Vertex $v$ contributes the product of the coordinate blocks
of its forward copy, backward copy and original. Define its private
gain as the decrease in dimension of the sum of all vertex blocks
when its block alone is removed. List precisely the vertices whose
private gain exceeds $t^3/2$. The sum of the private gains is at most
the dimension of the ambient quotient, bounded by $(pt)^3$.
Indeed each private gain is at most that vertex's increment when
adding the blocks one at a time. This proves the list bound.

Suppose $v$ is an essential nonterminal witnessed by $A,B$. Fix a
minimum cut $X$ for that pair. In either direction the originals in
$X$ are linkable. So are $X$ together with the copy of $v$. Otherwise
a blocker of size at most $|X|$ projects to a minimum cut of the original
graph. A deleted copy would waste one unit. If the copy of $v$ survives,
the projected cut can omit $v$, since reaching $v$ for the first time
would also reach its copy. This contradicts essentiality. In contrast,
for $w\notin X$, the copy of $w$ together with $X$ has a blocker of
size $|X|$ in at least one direction. Otherwise $w$ would be reachable
from both ends avoiding $X$. The [graph proof](OCT/Essential.lean)
handles source and sink deletions explicitly.

Project the three factors further, by $L(X,A)$ forward, by $L(X,B)$
backward and by $L(X\setminus\{v\},A)$ forward. The image of $v$'s
block has dimension at least $(t-e)^3$. Each other cut vertex vanishes
in the third factor. Every other vertex loses all but at most $e$
dimensions in one of the first two factors, so its image has dimension
at most $et^2$. The original private gain of $v$ is therefore at least
$(t-e)^3-net^2>t^3/2$. This proves retention without enumerating active
pairs. [PrivateRank](OCT/PrivateRank.lean) implements the quotient
calculation by ordinary ranks of explicit integer matrices.

The number of entries and their bit lengths are polynomial in $n$.
For an integer matrix $A$ the rank over the rationals is the degree
of $\det(I-zA^\top A)$, by symmetry and equality of the two kernels.
[TapeRank](OCT/TapeRank.lean) computes this with the polynomial-time
determinant construction. [Cubic.exists_cover](OCT/Cubic.lean)
combines all stages with a bounded bypass loop and the stack compiler.
The resulting degree and dimensions can be very large.

### 11.2. SAT and the unconditional rate

[CSLib Frontier's native model counter](https://github.com/cslib-community/cslib-frontier/blob/225558fa01522cc77217ded9ca1f576067756409/CslibFrontier/Computability/Complexity/FineGrained/CountingNativeModelCount.lean)
is imported as a Lean theorem at fixed width 3. Use the ordered CNF
encoding, retaining repeated clauses and literal signs. All declared
variables occur in the padded calls, hence the variable count is exactly
$N$. The last digit of the counter output, least significant bit first,
is true precisely for a positive count, with false as the default for
an empty output. [SatCodec](OCT/SatCodec.lean) proves preservation of
semantics and polynomial-time recoding. [NativeMachine](OCT/NativeMachine.lean)
translates the native machine to the finite tape model. Including
recoding and restarts gives polynomial slowdown. [SatBridge](OCT/SatBridge.lean)
therefore supplies a SAT program with exponent

$$O\!\left(N(\log\log(N+16))^2/\sqrt{\log(N+16)}\right).$$

For this rate take a scheduled $i$ with
$2^i=\Theta((\log m)^{1/4}/\sqrt{\log\log m})$ for large $m$.
Then $b=\Theta(m\sqrt{\log\log m}/(\log m)^{1/4})$.
Both $b\log(2m/b)$ and the SAT exponent on $2346m2^i$ variables
are $O(m(\log\log m)^{3/2}/(\log m)^{1/4})$. The output and all
restart overheads fit this rate. [InterpolationRate](OCT/InterpolationRate.lean)
proves the estimate for the same schedule and [Unconditional](OCT/Unconditional.lean)
instantiates both vertex and edge machine theorems. The sharper
single-$\log\log k$ bound in §1 uses the stronger SAT premise.
