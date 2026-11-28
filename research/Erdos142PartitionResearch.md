# What the weighted count in PR 14031 can tell us about Erdős #142

Let $r_k(N)$ be the largest size of a subset of $[0,N)$ containing no nonconstant $k$-term arithmetic progression. Throughout, $k\ge3$ is fixed. Let $I_k(N)$ count all such subsets and $Z(N,q)$ sum $q^{|A|}$ over them. Write $Z_D(N,q)$ for the sum when only progressions with a positive common difference in $D$ are forbidden.

**Result.** Checking the best possible $t$ common differences on $N$ points gives, within constant factors, precisely the information at interval length $t$. This holds even if the differences are selected separately for every $N$ and can be arbitrarily far apart. As a consequence, for each fixed $\alpha<1$ with $\alpha>0$, there are arbitrarily large $N$ for which checking even $N^\alpha$ differences overestimates the true extremum by an unbounded factor. There is also a positive result: on most dyadic scales the extremum can be estimated to vanishing relative error from a shorter interval. Neither conclusion gives its order for all $N$.

## What is reusable

The submitted proof filters the powerset by multiplying one zero-or-one factor for every forbidden progression. Its lemmas **partition_eq_filtered_sum** and **weighted_card_bounds** imply $q^r\le Z(N,q)\le I_k(N)q^r$ for $q>1$ and $r=r_k(N)$. The submission uses $\log q=(N+1)^2$, so its estimate is driven by the single largest term. [Richardson's PR #14031](https://github.com/lefttosolve2/open-math-agents/pull/14031/files).

Morris, Ortega and Rué prove $\log I_k(N)\le C_k r_k(N)$ for every $N$. Every subset of an extremiser is admissible, giving the reverse inequality $\log I_k(N)\ge(\log 2)r_k(N)$. The published result therefore allows $q=1$ for the order-of-magnitude problem. More generally, for $q\ge1$,
$$
r_k(N)\log(1+q)\le\log Z(N,q)\le r_k(N)(C_k+\log q).
$$
The sharp counting asymptotic in their paper has extra hypotheses; only their all-$N$ constant-factor bound is used here. [Morris, Ortega and Rué, abstract and Theorem 1.4](https://arxiv.org/abs/2607.17746).

## What $t$ differences can detect

Let $r_{k,D}(N)$ be the largest size allowed by the difference checks in $D$. For $1\le t\le N$,
$$
\frac{N}{8t}r_k(t)\ \le\ \inf_{|D|=t} r_{k,D}(N)\
\le\ \left\lceil\frac Nt\right\rceil r_k(t).
$$
For the upper bound take $D=\{1,\ldots,t\}$ and split the interval into blocks of at most $t$ consecutive sites. Each block contains at most $r_k(t)$ occupied sites. [Lean block bounds](Erdos142PartitionBlocks.lean).

For the lower bound fix any $D$ of size $t$ and choose a progression-free $B\subset[0,t)$ of size $r_k(t)$. Choose a point $\theta$ uniformly on the circle $\mathbb R/\mathbb Z$. For each positive $d$, $d\theta$ is uniform. The chance that some $d\in D$ has distance less than $1/(4t)$ to an integer is at most $1/2$, by the union bound. Fix a $\theta$ avoiding all these events. For each $b\in B$, put a half-open arc of length $1/(8t)$ beginning at $b/(2t)$. Their union $U$ has measure $|B|/(8t)$. Averaging a common shift $v$ gives some set $A=\{0\le n<N:n\theta+v\in U\}$ of size at least $N|B|/(8t)$.

Suppose $n,n+d,\ldots,n+(k-1)d$ lie in $A$, with $d\in D$. After multiplying the circle coordinates by $2t$, write each as its integer label $b_i$ plus an error in $[0,1/4)$, modulo $2t$. The second differences vanish modulo $2t$ before rounding. The errors have second differences of magnitude less than $1/2$, so the integer labels have second difference zero modulo $2t$. Its magnitude is at most $2t-2$, hence it is zero over the integers. The labels form an ordinary progression in $B$; reversal covers a negative step. All labels must therefore coincide. The first two points would then occupy the same short arc, contradicting the choice of $\theta$. The file [Erdos142Temperature.lean](Erdos142Temperature.lean) implements a finite modular version with double counting in place of measure.

Subsets of the resulting $A$ contribute $(1+q)^{|A|}$. Conversely, restriction to consecutive blocks bounds the sum by a product of at most $\lceil N/t\rceil$ copies of $Z(t,q)$. Thus, uniformly in $q\ge1$,
$$
\inf_{|D|=t}\log Z_D(N,q)\asymp_k (N/t)\,r_k(t)\log(1+q).
$$
This is a two-sided estimate for the truncated version of the actual sum in the submission. It also applies as a lower bound to a deterministic test that chooses its next difference using only the preceding yes/no answers about the presence of a progression. Every truly admissible set follows the all-negative branch. All sets avoiding the differences queried on that branch follow it as well.

## A lower estimate that glues independent blocks

Write $N=2tm$ for this construction. For each progression-free set $B$ of high indices in $[0,m)$, put an arbitrary **nonempty** admissible subset $A_j$ of $[0,t)$ in each block $2tj+[0,t)$, $j\in B$. A progression has constant successive low-digit differences: these differences are all congruent modulo $2t$ and lie in $(-t,t)$. Subtraction shows that the high indices also form an ordinary progression. Since $B$ is free, all high indices are equal, and the progression would have to occur inside one $A_j$. This proves admissibility and gives the exact weighted count of this subfamily by summing first over its block support. In particular,
$$
Z_k(2tm,q)\ \ge\ Z_k\big(m,Z_k(t,q)-1\big),\qquad
r_k(2tm)\ \ge\ r_k(m)r_k(t).
$$
The subtraction of one excludes the empty configuration in each used block, so every constructed set has a unique support. Taking $m=\lfloor N/(2t)\rfloor$ and using monotonicity extends the bounds to general $N\ge2t$. Together with the upper block bound and Behrend's construction, this bounds the error factor of the block extremal estimate by $O(\exp[C\sqrt{\log(2+N/t)}])$ at **every** scale. For instance, shortening by a polylogarithmic factor costs at most $\exp(O(\sqrt{\log\log N}))$. A constant-factor guarantee is stronger. [Checked block construction](Erdos142PartitionGlue.lean).

## Arbitrarily large hard scales

Put $\rho_j=r_k(2^j)/2^j$ and $b_j=-\log\rho_j$. Splitting an interval into two shows that $b_j$ is nondecreasing. A quantitative upper bound $r_k(N)\le C_kN\exp[-c_k(\log N)^\eta]$ implies $b_j\ge c j^\eta$ eventually, after reducing $c>0$. For $k=3$ one can use Kelley and Meka. The September 2026 quasipolynomial bound gives such an $\eta>0$ for every fixed $k\ge3$. [Kelley and Meka](https://arxiv.org/abs/2302.05537) · [Quasipolynomial Bounds for Arithmetic Progressions](https://github.com/openai/math/tree/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026).

Take $0<\gamma<\eta$. There are unbounded record indices $j$ of $b_j/j^\gamma$ on the positive integers. At each of these, for every $1\le i\le j$,
$$
b_j-b_i\ge \bigl(1-(i/j)^\gamma\bigr)b_j.
$$
Fix $0<\alpha<1$, $N=2^j$, $t=\lfloor N^\alpha\rfloor$, and $i=\lfloor\alpha j\rfloor$. Since $2^i\le t<2^{i+1}$, $r_k(t)/t\ge\rho_i/2$. The preceding theorem gives, for **every** choice of $t$ differences,
$$
\frac{r_{k,D}(N)}{r_k(N)}
\ \ge\ \frac1{16}\exp(b_j-b_i)
\ \ge\ \frac1{16}\exp\!\big((1-\alpha^\gamma)c j^\eta\big).
$$
The same divergence holds for the ratio of restricted to unrestricted log partition sums for all $q\ge1$, with constants depending only on $k$. A single sequence of record indices works for every fixed $\alpha$. This is a subsequence assertion.

## A positive extrapolation on most dyadic scales

Behrend's lower bound, valid for all $k\ge3$ because a 3-term-free set is also $k$-term-free, gives $0\le b_j\le C\sqrt j+C$. For $J\le j<2J$ and $1\le h\le J$,
$$
\sum_{j=J}^{2J-1}(b_j-b_{j-h})\le h\,b_{2J}.
$$
To prove it, expand the $h$-step increases into one-step increments; each nonnegative increment occurs at most $h$ times. For fixed $0<\epsilon<1/2$ choose $h=\lfloor J^{1/2-\epsilon}\rfloor$. Outside at most $O(J^{1-\epsilon/2})$ exponents in the band, $b_j-b_{j-h}\le J^{-\epsilon/2}$. Hence the computable upper estimate
$$
r_k(2^j)\ \le\ 2^h r_k(2^{j-h})\ \le\ \exp(J^{-\epsilon/2})r_k(2^j)
$$
holds there. Taking successive bands $J=2^a$ proves density one **among exponents**. The estimate relies on calculating the smaller extremum; it is not an explicit asymptotic formula. Its proof gives a bound on the fraction of exceptional scales, without identifying each exception in advance. [Behrend bound and improvements](https://arxiv.org/abs/2406.12290) · [Checked sliding-window and record lemmas](Erdos142RegularScales.lean).

This also estimates ordinary interval lengths in every good octave. Let $M=2^j$, $t=2^{j-h}$, and $M/2\le n\le M$. If $r_k(M)\ge e^{-\delta}(M/t)r_k(t)$, subadditivity and the block bound give
$$
\frac{n-\delta M-t}{t}r_k(t)\le r_k(M)-r_k(M-n)\le r_k(n)
\le \frac{n+t}{t}r_k(t).
$$
Here $1-e^{-\delta}\le\delta$. Both endpoints are therefore $(1+o(1))(n/t)r_k(t)$ uniformly across that octave. Bad octaves have density zero among octave indices, hence their union has logarithmic density zero among positive integer lengths (each octave has bounded harmonic mass). Ordinary natural density one is not established.

The estimate is algorithmic on the stated set of scales. Enumerate only admissible subsets of the smaller interval, appending elements in increasing order. Test each extension for a progression ending at the new largest element. Every admissible set is reached exactly once, so the cost is at most a polynomial in the smaller interval length times its number of admissible subsets. By the counting theorem this is $\exp(O_k(r_k(2^{j-h}))+O_k(j))$. On the good scales $r_k(2^{j-h})=(1+o(1))2^{-h}r_k(2^j)$, so the algorithm takes $\exp(o(r_k(2^j)))$ time and achieves vanishing relative error there. The enumeration can still be expensive.

There is an analogous positive result for the count itself. For fixed $q\ge1$, replace $\rho_j$ by $\log Z(2^j,q)/(2^j\log(1+q))$. Submultiplicativity gives the same monotonicity. The subset lower bound makes this new density at least $\rho_j$ and the full powerset bounds it above by one. The same proof therefore gives a relative-error approximation to the **logarithm** of the unrestricted sum by the logarithm of the independent-block product on a density-one set of dyadic exponents.

## Exact and approximate transfer, and signed expansions

There are separate difficulties in evaluating the full sum by exact left/right transfer or low-degree upper estimates. [Proofs of the transfer and sieve statements](Erdos142PartitionMethods.md). These are obstructions to specific techniques. They say nothing about the cost of all algorithms for the single scalar $Z(N,1)$.

## Remaining gap

The reduction to the ordinary counting problem is sound. Difference truncation estimates the density at the shorter scale; at the record scales that density is provably much too large. A uniform estimate of the loss contributed by progressions spanning blocks is still missing. Neither an accepted solution of Erdős #142 nor priority for these lemmas is claimed.

