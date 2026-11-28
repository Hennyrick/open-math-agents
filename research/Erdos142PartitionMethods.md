# Transfer tables and polynomial sieves for the progression-free partition sum

These results concern two concrete ways to estimate the sum from [PR #14031](https://github.com/lefttosolve2/open-math-agents/pull/14031/files). The [main note](Erdos142PartitionResearch.md) gives the difference-restriction theorem and the smaller-interval extrapolation.

## Splitting an interval in half

Fix $k\ge3$, let $N\ge8k$, and take $m=\lfloor N/(4k)\rfloor$. Choose a largest progression-free $X\subset[0,m)$ and write $r=|X|$. Place $k$ layers $2mj+X$, $0\le j<k$, translating them so that the first layer lies to the left of the midpoint cut and the other layers to its right. For example translate by $\lfloor N/2\rfloor-2m$.

Every progression in the union of the layers is a complete column: it has the same low digit $x\in X$ in every layer. To see this, the differences of successive low digits lie strictly between $-m$ and $m$, and are congruent modulo $2m$. They therefore coincide as integers. Since $X$ is progression-free, the common difference of the low digits is zero. A nonconstant arithmetic progression of $k$ layer indices in $[0,k)$ traverses every layer. [Lean proof of the resulting disjointness criterion](Erdos142TransferCut.lean).

Allow sites indexed by $S\subseteq X$ in the first layer and $T\subseteq X$ in the last layer. Occupy every intermediate layer. The result is progression-free exactly when $S\cap T=\varnothing$. Thus the zero-one table of compatibility across the cut contains the Boolean disjointness matrix on $r$ bits. Complementing columns and ordering by size makes this submatrix triangular with nonzero diagonal. Its rank is $2^r$ over every field. The proof permits arbitrary nonzero weights on compatible entries. The same rank holds for the complete table of restricted partition sums at any nonzero activity in the field: summing over subsets of allowed left and right sites and weighting them amounts to invertible triangular transforms on both sides. [Checked rank and transform lemmas](Erdos142DisjointRank.lean).

For the full interval, the exact rank of the compatibility table is at most the number of valid left subsets. By the Morris–Ortega–Rué bound that number is at most $\exp(O_k(r_k(N)))$. Conversely the interval splits into at most $8k$ blocks of length $m$, so $r_k(N)\le8k\,r_k(m)$. Consequently the logarithm of the exact transfer rank is itself $\Theta_k(r_k(N))$.

## Entrywise approximation of the restricted sums

In the same layers, now sum over every subset of the allowed sites, giving it weight $q^{|A|}$, $q>0$. The only forbidden edges are disjoint columns. The resulting table is exactly
$$
(1+q)^{(k-2)r+|S|+|T|}\, a^{|S\cap T|},
\qquad a=1-\left(\frac{q}{1+q}\right)^k.
$$
Remove the row and column factors. Complement the column index and rescale the remaining rows and columns to obtain the Hamming kernel $K(S,T)=a^{|S\triangle T|/2}$. These positive scalings preserve rank and relative error.

If a real matrix $B$ approximates every entry of this kernel to within $1\pm\epsilon$, $0\le\epsilon<1$, its trace is at least $(1-\epsilon)2^r$, and its squared Frobenius norm is at most $(1+\epsilon)^2 2^r(1+a)^r$. Applying $|\operatorname{tr} B|^2\le\operatorname{rank}(B)\|B\|_F^2$ yields
$$
\operatorname{rank}(B)\ge
\left(\frac{1-\epsilon}{1+\epsilon}\right)^2
\left(\frac2{1+a}\right)^r .
$$
At $q=1$, $k=3$, the exponential base is $16/15$. This bound also allows signed real factors. [Checked approximate-rank inequalities](Erdos142ApproxRank.lean).

The order-of-magnitude question only needs the logarithm of a single unrestricted sum to within a constant factor. Indeed, at $q=1$ ignoring all constraints in this very example gives a rank-one table whose logarithm overestimates the true logarithm by a factor at most $k/\log_2(2^k-1)$. Thus one cannot use the approximate-rank theorem as a lower bound for the actual precision requested by Erdős.

## What truncating inclusion–exclusion does

Let $M$ be the number of forbidden progressions, $e(S)$ the number contained in a configuration $S$, and $U_j$ the ordinary inclusion–exclusion sum truncated after interactions among $j$ edges. Summing binomial coefficients configuration by configuration gives exactly
$$
U_j-Z(N,q)=(-1)^j\sum_{e(S)>j}q^{|S|}\binom{e(S)-1}{j}.
$$
If $j<M$, the entire interval contributes at least $q^N$ to the absolute error. At the activity in PR #14031, $Z(N,q)\le2^Nq^{N-1}<q^N$ for $N\ge k$. Thus every proper even truncation gives a normalised upper estimate of at least $N$; every proper odd truncation is negative. This includes truncation just one term short of the complete expansion. [Checked configuration identity and bounds](Erdos142SieveBarrier.lean).

## Nonnegative polynomial upper estimates at ordinary activity

Consider a polynomial $W$ in the site indicators, with multilinear degree at most $d$ and $W(\varnothing)=1$. For $q\ge1$ the checked inequality is
$$
\sum_{S\subseteq[N]} |W(S)|q^{|S|}
\ \ge\ \frac{(1+q)^N}{\sum_{j=0}^d {N\choose j}q^j}.
$$
One proof uses the product measure with single-site occupancy $q/(1+q)$. Its orthogonal coordinate function takes values $\sqrt q$ at zero and $-1/\sqrt q$ at one. Expand in products of at most $d$ such functions and evaluate at the empty set. Taking absolute values gives the inequality, since each coordinate contributes at most $q$ in absolute value to the evaluation kernel. The Lean proof uses the equivalent recursion on the two slices and their difference. [Checked biased-cube bound](Erdos142BiasedSieve.lean).

At $q=1$, any nonnegative majorant of the admissibility indicator of degree at most $(1/2-\delta)N$, for fixed $\delta>0$, has exponentially large total mass by the binomial tail bound. A majorant taking value above one at the empty set satisfies the same lower bound by scaling. The actual count has logarithm $o(N)$ by the counting theorem and Szemerédi's theorem. Hence this method cannot give a constant-factor estimate of that logarithm. A polynomial in progression-event indicators of degree $j$ has site degree at most $kj$. This restriction applies to nonnegative majorants; signed estimators can exploit cancellation.

