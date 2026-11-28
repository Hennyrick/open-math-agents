# Two conjectures on the growth of integer sequences

[Read the five-page proof note (PDF)](sequence-growth-proofs.pdf) · [LaTeX source](sequence-growth-proofs.tex)

Public preprint, 28 November 2026. Published by [Hennyrick](https://github.com/Hennyrick). OpenAI Codex developed and wrote the proofs at Hennyrick’s request. Additional AI agents checked the arguments. The note has not undergone independent human peer review.

## The average of a multiplicative function

For the multiplicative function defined by $D(1)=1$ and $D(p^e)=ep^{e-1}$ on prime powers, let $A(N)$ be the arithmetic mean of $D(1),\ldots,D(N)$. Pages 1–3 prove

$$
\lim_{N\to\infty}\frac{\log A(N)}{(\log N/\log\log N)^{2/3}}=\left(\frac{3}{2}\right)^{5/3}.
$$

The proof uses a divisor sum with nonnegative terms, the prime number theorem, and matching upper and lower estimates. Le Duy Phuc proposed this asymptotic on 27 November 2026. [Archived conjecture, A203639](https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A203/A203639.seq) · [OEIS revision history](https://oeis.org/history?seq=A203639)

## The leading coefficient of a generalised Catalan sequence

Pages 4–5 prove a coefficient estimate for a two-parameter family of quadratic generating functions. For A023433 it gives the exact leading coefficient conjectured by Le Duy Phuc on 27 November 2026. Václav Kotěšovec had recorded the exponential growth rate and a numerical estimate of the coefficient in 2014. [Archived conjecture, A023433](https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A023/A023433.seq) · [OEIS revision history](https://oeis.org/history?seq=A023433)

A search completed on 28 November 2026 found no earlier public proof of either exact claim. The note lists the mathematical sources and describes the scope of that search.
